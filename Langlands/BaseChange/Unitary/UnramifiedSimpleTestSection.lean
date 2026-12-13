import Langlands.BaseChange.Unitary.UnramifiedSimpleCellGeometry
import Langlands.BaseChange.Unitary.SimilitudeGroupTopology
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation
import Langlands.Representation.Induction.ClosedSemidirectFixedVectors
import Langlands.Representation.Induction.CompactLocalSection

/-! # A section detecting the nonidentity cell -/

noncomputable section
open Filter Topology Set
open scoped Pointwise
namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

open Induction in
private lemma section_on_cell [NonarchimedeanGroup G] [LocallyCompactSpace G]
    (P V : Subgroup G) (hp : IsClosed (P : Set G)) (w : G) (hw : w ∉ P)
    (he : IsEmbedding fun a : P × V => (a.1 : G) * w * (a.2 : G))
    (σ : Representation ℂ P ℂ) (hs : ∀ᶠ p in 𝓝 (1 : P), σ p 1 = 1) :
    ∃ f : SmoothFunctions P σ, eval P σ f 1 = 0 ∧ eval P σ f w = 1 ∧
      ∀ x : V, eval P σ f (w * x) ≠ 0 → eval P σ f (w * x) = 1 := by
  let cell := fun a : P × V => (a.1 : G) * w * (a.2 : G)
  have hs' : ∀ᶠ a : P × V in 𝓝 (1, 1), σ a.1⁻¹ 1 = 1 :=
    (show Tendsto (fun a : P × V => a.1⁻¹) (𝓝 (1, 1)) (𝓝 (1 : P)) from by
      simpa using (show Continuous (fun a : P × V => a.1⁻¹) from continuous_fst.inv).tendsto ((1 : P), (1 : V))).eventually hs
  rw [show 𝓝 ((1 : P), (1 : V)) = comap cell (𝓝 w) by
    simpa [cell] using he.isInducing.nhds_eq_comap ((1 : P), (1 : V))] at hs'
  obtain ⟨O, hO, hσ⟩ := mem_comap.mp hs'
  have hK' : ∀ᶠ k in 𝓝 (1 : G), w * k ∈ O ∧ w * k ∉ P := by
    have ht : Tendsto (fun k : G => w * k) (𝓝 1) (𝓝 w) := by
      have hc : Continuous (fun k : G => w * k) := by fun_prop
      simpa only [mul_one] using hc.tendsto 1
    exact ht (inter_mem hO (hp.isOpen_compl.mem_nhds hw))
  obtain ⟨K, hK, hsub⟩ := Langlands.compactOpenSubgroupBasis G _ hK'
  have hsmall (p : P) (x : V) (k : K) (e : cell (p, x) = w * k) : σ p⁻¹ 1 = 1 :=
    hσ (a := (p, x)) (by change cell (p, x) ∈ O; rw [e]; exact (hsub k.property).1)
  have hv : (1 : ℂ) ∈ fixedVectors σ (conjOpenSubgroup P K w).toSubgroup := by
    intro p
    have hk : w⁻¹ * ((p : P) : G) * w ∈ K := mem_conjOpenSubgroup.mp p.property
    have h := hsmall (p : P)⁻¹ 1 (⟨_, hk⟩ : K)⁻¹ (by simp [cell, mul_assoc])
    simpa using h
  let f := (compactDoubleCosetSection P σ K hK w 1 hv).val
  have supp (g : G) (hg : eval P σ f g ≠ 0) : ∃ p : P, ∃ k : K, (p : G) * g = w * k := by
    obtain ⟨k, hk, heq⟩ := compactDoubleCosetSection_support_subset P σ K hK w 1 hv
      (show quotientMap P g ∈ quotientSupport P (eval P σ f) from ⟨g, hg, rfl⟩)
    have hp' : w * k * g⁻¹ ∈ P := QuotientGroup.rightRel_apply.mp (Quotient.exact heq.symm)
    exact ⟨⟨_, hp'⟩, ⟨k, hk⟩, inv_mul_cancel_right _ _⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · by_contra hf
    obtain ⟨p, k, hk⟩ := supp 1 hf
    rw [mul_one] at hk
    exact (hsub k.property).2 (hk ▸ p.property)
  · simpa using compactDoubleCosetSection_apply P σ K hK w 1 hv 1 1
  · intro x hx
    obtain ⟨p, k, hk⟩ := supp _ hx
    have hl := hsmall p x k (by simpa [cell, mul_assoc] using hk)
    have h := compactDoubleCosetSection_apply P σ K hK w 1 hv p⁻¹ k
    rw [mul_assoc, ← hk, Subgroup.coe_inv, inv_mul_cancel_left, hl] at h
    exact h

variable {B : BorelData G} [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The composite of the Levi projection with the torus valuation has open kernel.
Each fiber is a translate of a closed set and the target lattice is countable. -/
private lemma projection_near_one [T2Space G] (T : TorusCoordinates B) :
    ∀ᶠ p in 𝓝 (1 : B.borel.P), B.borel.projection p ∈ B.torusLevel.subgroup := by
  have : LocallyCompactSpace B.borel.P := B.borel.closed_P.locallyCompactSpace
  let v := T.valuation.comp B.borel.projection
  have hker : IsClosed (v.ker : Set B.borel.P) := by
    have he : (v.ker : Set B.borel.P) = (Subtype.val : B.borel.P → G) ⁻¹'
        ((B.borel.U : Set G) * (Subtype.val '' (B.torusLevel.subgroup : Set B.borel.M))) := by
      ext p
      change B.borel.projection p ∈ T.valuation.ker ↔ _
      rw [T.ker_valuation]
      constructor
      · intro hp
        exact ⟨_, (B.borel.decomposition p).1.property, _, ⟨_, hp, rfl⟩,
          B.borel.decomposition_val p⟩
      · rintro ⟨u, hu, _, ⟨m, hm, rfl⟩, he⟩
        rw [← show B.borel.combine ⟨u, hu⟩ m = p from Subtype.ext he, B.borel.projection_combine]
        exact hm
    rw [he]
    exact (B.borel.closed_U.mul_right_of_isCompact
      (B.torusLevel.isCompact.image continuous_subtype_val)).preimage continuous_subtype_val
  let F := fun l => {p | v p = l}
  have hc : ∀ l, IsClosed (F l) := by
    intro l
    let q := B.borel.sectionM (T.uniformizer l)
    have hq : v q = l := by simp [v, q, T.valuation_uniformizer]
    have he : F l = (fun p => p * q⁻¹) ⁻¹' (v.ker : Set B.borel.P) := by
      ext p
      change v p = l ↔ v (p * q⁻¹) = 1
      rw [map_mul, map_inv, hq, mul_inv_eq_one]
    rw [he]
    exact hker.preimage (by fun_prop)
  have : Countable (Multiplicative (Fin T.rank → ℤ)) := inferInstanceAs (Countable (Fin T.rank → ℤ))
  obtain ⟨l, p, hp⟩ := nonempty_interior_of_iUnion_of_closed hc
    (eq_univ_of_forall fun p => mem_iUnion.mpr ⟨v p, rfl⟩)
  have hp' : v p = l := show p ∈ F l from interior_subset hp
  have ht : Tendsto (fun q => p * q) (𝓝 1) (𝓝 p) := by
    have h : Continuous (fun q => p * q) := by fun_prop
    simpa only [mul_one] using h.tendsto 1
  filter_upwards [ht (mem_interior_iff_mem_nhds.mp hp)] with q hq
  change v (p * q) = l at hq
  rw [map_mul, hp', mul_eq_left] at hq
  rw [← T.ker_valuation]
  exact hq

open scoped CategoryTheory.MonObj
open _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} {D : RationalRootModel M R}

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
private lemma rational_borel_topology (M : RationalBorelModel k B) :
    T2Space G ∧ TotallyDisconnectedSpace G := by
  let : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  let : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let : TopologicalSpace (rationalPoints M.group) := rationalPointTopology k M.group.X
  have : T2Space (rationalPoints M.group) := rationalPoint_t2Space k M.group
  have : TotallyDisconnectedSpace (rationalPoints M.group) :=
    rationalPoint_totallyDisconnectedSpace_of_localField k M.group.X
  let E : rationalPoints M.group ≃ₜ G :=
    { toEquiv := M.points.toEquiv
      continuous_toFun := M.topology.continuous
      continuous_invFun := (M.points.toEquiv.isHomeomorph_iff.mp M.topology).2 }
  exact ⟨E.t2Space, E.totallyDisconnectedSpace⟩

lemma exists_simple_test_section (hg : UnramifiedSimpleCellGeometry R M D)
    (χ : B.UnramifiedCharacter) {i : Fin R.count} (hi : i ∈ R.simple)
    {n : B.WeylRepresentative} (hn : n.classOf = R.reflection i) :
    let w := (n.element : G)⁻¹
    ∃ f : B.principalSeries χ, B.eval χ f 1 = 0 ∧ B.eval χ f w = 1 ∧
      ∀ x : B.intertwiningRadical n, B.eval χ f (w * x) ≠ 0 → B.eval χ f (w * x) = 1 := by
  intro w
  obtain ⟨he, hd, -⟩ := hg i hi n hn
  obtain ⟨h₂, ht⟩ := rational_borel_topology M
  have : NonarchimedeanGroup G := nonarchimedeanGroup_of_totallyDisconnected
  have hw : w ∉ B.borel.P := fun h => disjoint_left.mp hd h ⟨(1, 1), by simp [w]⟩
  refine section_on_cell B.borel.P (B.intertwiningRadical n) B.borel.closed_P w hw he
    (B.trivialRadical.inducingRepresentation χ.smoothCharacter.toSmoothRep.representation) ?_
  filter_upwards [projection_near_one T] with p hp
  have hδ : B.borel.halfModulus (B.borel.projection p) = 1 :=
    ClosedSemidirect.halfModulus_eq_one_of_mem_compactOpen B.level.openSubgroup B.level.isCompact hp
  have hχ : χ.toMonoidHom (B.borel.projection p) = 1 := χ.trivial_on_level hp
  change (1 * (B.borel.halfModulus (B.borel.projection p) : ℂ)) *
    ((χ.toMonoidHom (B.borel.projection p) : ℂ) * 1) = 1
  simp [hδ, hχ]

end Langlands.BaseChange.Unitary.PrincipalSeries
