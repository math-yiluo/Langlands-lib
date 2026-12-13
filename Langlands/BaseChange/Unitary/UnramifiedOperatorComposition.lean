import Langlands.BaseChange.Unitary.UnramifiedIntegralProduct

/-! # Composition of polynomial intertwining families -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open BorelData Langlands.Group.RelativeWeyl

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} {D : RationalRootModel M R}
  [NonarchimedeanGroup G] [LocallyCompactSpace G]

namespace PolynomialComposition

abbrev Family (w : B.W) := ∀ χ ψ : B.UnramifiedCharacter,
  ψ.toMonoidHom = χ.weylCharacter w → WeylIntertwiner χ ψ

variable {w u : B.W} {v : B.WeylRepresentative}

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
theorem target (hv : v.classOf = w) {χ ψ : B.UnramifiedCharacter}
    (h : ψ.toMonoidHom = χ.weylCharacter (u * w)) :
    ψ.toMonoidHom = (v.translate χ).weylCharacter u := by
  ext m
  simp only [h, WeylRepresentative.translate, UnramifiedCharacter.weylCharacter, hv, mul_inv_rev,
    map_mul, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.mul_apply]

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
theorem translate_eq (hv : v.classOf = w) (χ : B.UnramifiedCharacter) :
    (v.translate χ).toMonoidHom = χ.weylCharacter w := congrArg χ.weylCharacter hv

def compose (hv : v.classOf = w) (A : Family w) (C : Family u) : Family (u * w) :=
  fun χ ψ h => (C (v.translate χ) ψ (target hv h)).comp
    (A χ (v.translate χ) (translate_eq hv χ))

variable {A : Family w} {C : Family u}

theorem rows (hv : v.classOf = w) (hA : IsPolynomialIntertwiningFamily R w A)
    (hC : IsPolynomialIntertwiningFamily R u C) (J : OpenSubgroup G) (κ : B.level.subgroup) :
    ∃ (m : ℕ) (a : Fin m → ℂ) (t : Fin m → B.borel.M) (x : Fin m → B.level.subgroup),
    ∀ χ ψ h (f : B.principalSeries χ),
      f ∈ fixedVectors (B.principalSeries χ).representation J.toSubgroup →
      B.eval ψ (compose hv A C χ ψ h f) κ =
        ∑ i, a i * (χ.toMonoidHom (t i) : ℂ) * B.eval χ f (x i) := by
  obtain ⟨m, a, t, x, hc⟩ := hC.1 J κ
  choose n b r y ha using fun i => hA.1 J (x i)
  let e := (Fintype.equivFin (Σ i, Fin (n i))).symm
  let d (p : Σ i, Fin (n i)) := a p.1 * b p.1 p.2
  let z (p : Σ i, Fin (n i)) := torusAction B.borel.M w⁻¹ (t p.1) * r p.1 p.2
  let q (p : Σ i, Fin (n i)) := y p.1 p.2
  refine ⟨_, d ∘ e, z ∘ e, q ∘ e, fun χ ψ h f hf => ?_⟩
  let L := A χ (v.translate χ) (translate_eq hv χ)
  have hL : L f ∈ fixedVectors (B.principalSeries (v.translate χ)).representation J.toSubgroup := by
    intro j
    exact (L.isIntertwining _ _ j.val f).symm.trans (congrArg L (hf j))
  change B.eval ψ (C _ _ (target hv h) (L f)) κ = _
  rw [hc _ _ _ _ hL]
  symm
  refine (Fintype.sum_equiv e _ (fun p => d p * (χ.toMonoidHom (z p) : ℂ) * B.eval χ f (q p))
    (fun _ => rfl)).trans ?_
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  unfold L
  rw [ha i _ _ _ f hf, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [d, z, q, WeylRepresentative.translate, UnramifiedCharacter.weylCharacter, hv,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, Units.val_mul]
  ring

theorem spherical (hv : v.classOf = w) (hA : IsPolynomialIntertwiningFamily R w A)
    (hC : IsPolynomialIntertwiningFamily R u C) (hI : UnramifiedBorelIwasawaDecomposition M)
    (hB : B.IsIwasawa) (χ ψ : B.UnramifiedCharacter) (h : ψ.toMonoidHom = χ.weylCharacter (u * w))
    (f : B.principalSeries χ) (hf : B.IsStandardSphericalVector χ f) (κ : B.level.subgroup) :
    B.eval ψ (compose hv A C χ ψ h f) κ = R.cNum (v.translate χ) u * R.cNum χ w := by
  obtain ⟨a, ha⟩ := CompactSections.spherical M hB (v.translate χ)
  let L := A χ (v.translate χ) (translate_eq hv χ)
  have he : L f = R.cNum χ w • a := by
    apply principalSeries_eq_of_eval_level hI
    intro x
    change B.eval _ (A _ _ _ f) x = R.cNum χ w * B.eval _ a x
    rw [hA.2.1 _ _ _ f hf, (CompactSections.standard_iff hI).mp ha, mul_one]
  change B.eval ψ (C _ _ (target hv h) (L f)) κ = _
  rw [he, map_smul]
  change R.cNum χ w * B.eval ψ (C _ _ _ a) κ = _
  rw [hC.2.1 _ _ _ a ha, mul_comm]

variable {i l : Fin R.count} {s : B.WeylRepresentative}

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
theorem z_translate (hv : v.classOf = w)
    (ht : R.action w (Multiplicative.ofAdd (R.coroot l)) = Multiplicative.ofAdd (R.coroot i))
    (χ : B.UnramifiedCharacter) : R.z (v.translate χ) i = R.z χ l := by
  let a := torusAction B.borel.M w⁻¹ (T.atUniformizer (R.coroot i))
  let b := T.atUniformizer (R.coroot l)
  have he : T.valuation a = T.valuation b := by
    dsimp only [a, b, TorusCoordinates.atUniformizer]
    rw [R.valuation_equivariant, T.valuation_uniformizer, T.valuation_uniformizer, ← ht,
      ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
  have hk : a * b⁻¹ ∈ B.torusLevel.subgroup := by
    rw [← T.ker_valuation, MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  have hc : χ.toMonoidHom (a * b⁻¹) = 1 := χ.trivial_on_level hk
  rw [map_mul, map_inv, mul_inv_eq_one] at hc
  unfold RootData.z
  rw [translate_eq hv]
  exact congrArg Units.val hc

/-- Add one simple factor on the left. The index `l` is the new inversion. -/
theorem step (H : SimpleStep M D i s) (hv : v.classOf = w)
    (hA : IsPolynomialIntertwiningFamily R w A)
    (hs : R.inversions (R.reflection i) = {i}) (hi : i ∉ R.inversions w⁻¹)
    (hl : l ∉ R.inversions w)
    (hinv : R.inversions (R.reflection i * w) = insert l (R.inversions w))
    (ht : R.action w (Multiplicative.ofAdd (R.coroot l)) = Multiplicative.ofAdd (R.coroot i))
    (hk : R.kind i = R.kind l) :
    IsPolynomialIntertwiningFamily R (R.reflection i * w) (compose hv A H.operator) := by
  have hC := H.polynomial hs
  refine ⟨rows hv hA hC, ?_, ?_⟩
  · intro χ ψ h f hf κ
    rw [spherical hv hA hC H.fac H.iwasawa χ ψ h f hf κ]
    simp only [RootData.cNum, hs, Finset.prod_singleton, hinv, Finset.prod_insert hl,
      z_translate hv ht, RootData.factorNum, hk]
  · intro n hn U du χ ψ h f hc g
    let v' : B.WeylRepresentative := ⟨s.element⁻¹ * n.element,
      B.level.subgroup.mul_mem (B.level.subgroup.inv_mem s.mem_level) n.mem_level⟩
    have hp : n.element = s.element * v'.element := (mul_inv_cancel_left _ _).symm
    have hv' : v'.classOf = w := by
      have he : n.classOf = s.classOf * v'.classOf := by
        simp only [WeylRepresentative.classOf, hp, QuotientGroup.mk_mul]
      rw [H.rep, hn] at he
      exact mul_left_cancel he.symm
    have hc' : R.InConvergenceCone χ w := fun j hj => hc j (by rw [hinv]; exact Finset.mem_insert_of_mem hj)
    have hz : ‖R.z (v.translate χ) i‖ < 1 := by
      rw [z_translate hv ht]
      exact hc l (by simp [hinv])
    have he := H.integral_product hp (by rw [hv']; exact hi) hv' hA χ (v.translate χ) ψ
      (translate_eq hv χ) (target hv h) hc' hz f g
    refine ⟨he.1, ?_⟩
    have hd : R.cDen χ (R.reflection i * w) = R.factorDen i (R.z (v.translate χ) i) * R.cDen χ w := by
      simp only [RootData.cDen, hinv, Finset.prod_insert hl, z_translate hv ht, RootData.factorDen, hk]
    dsimp only
    rw [hd]
    exact he.2

open MeasureTheory Langlands.ClosedSemidirect LaurentRows
attribute [local instance] subgroupMeasurableSpace

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
theorem eq_one_character {χ ψ : B.UnramifiedCharacter}
    (h : ψ.toMonoidHom = χ.weylCharacter 1) : ψ = χ := by
  apply UnramifiedCharacter.ext'
  ext x
  simp [h, UnramifiedCharacter.weylCharacter]

def identityFamily : Family (1 : B.W) := fun χ ψ h => by
  obtain rfl := eq_one_character h
  exact Representation.IntertwiningMap.id _

set_option maxHeartbeats 600000 in
/-- Even a nontrivial compact representative of the identity gives the identity operator. -/
theorem identity (hd : UnramifiedRadicalDecomposition R M D) (hm : UnramifiedRootModuli R M D)
    (hI : UnramifiedBorelIwasawaDecomposition M) (hi : R.inversions 1 = ∅) :
    IsPolynomialIntertwiningFamily R 1 identityFamily := by
  refine ⟨?_, ?_, ?_⟩
  · intro J κ
    refine ⟨1, fun _ => 1, fun _ => 1, fun _ => κ, fun χ ψ h f _ => ?_⟩
    obtain rfl := eq_one_character h
    simp [identityFamily]
  · intro χ ψ h f hf κ
    obtain rfl := eq_one_character h
    rw [RootData.cNum, hi, Finset.prod_empty]
    exact (CompactSections.standard_iff hI).mp hf κ
  · intro n hn U du χ ψ h f hc g
    obtain rfl := (eq_one_character h).symm
    let s : B.WeylRepresentative := ⟨1, B.level.subgroup.one_mem⟩
    have he : n.classOf = s.classOf := hn
    have ht : (n.element : G)⁻¹ ∈ B.borel.M := by
      simpa only [s, Subgroup.coe_one, mul_one] using D.ratio_mem he
    obtain ⟨hop, -⟩ := hm.2
    have hx (x : U) : (x : G) = 1 := by
      obtain ⟨hU, hO⟩ := (SimpleStep.radical_mem n _).mp x.property
      have ho : (x : G) ∈ B.opposite := by
        rw [Subgroup.mem_normalizer_iff.mp (hop ht), inv_inv]
        exact hO
      have hh : (x : G) ∈ B.borel.U ⊓ B.opposite := ⟨hU, ho⟩
      rwa [hd.1, Subgroup.mem_bot] at hh
    have hu : du Set.univ = 1 := by
      have hk : {x : U | (x : G) ∈ B.level.subgroup} = Set.univ :=
        Set.eq_univ_of_forall fun x => by rw [Set.mem_ofPred, hx]; exact B.level.subgroup.one_mem
      rw [← hk]
      exact levelHaarOn_level B.level (B.isClosed_intertwiningRadical n)
    have : IsProbabilityMeasure du := ⟨hu⟩
    let m : B.borel.M := ⟨_, ht⟩
    have hm' : (m : G) ∈ B.level.subgroup := B.level.subgroup.inv_mem n.mem_level
    have hF (x : U) : B.eval χ f ((n.element : G)⁻¹ * x * g) = B.eval χ f g := by
      rw [hx, mul_one, show (n.element : G)⁻¹ = (B.borel.sectionM m : G) from
        (Triple.sectionM_val B.borel m).symm, eval_left, Triple.projection_sectionM,
        ← Units.val_mul, ← MonoidHom.mul_apply, show (B.borel.halfModulus * χ.toMonoidHom) m = 1
          from sphericalCharacter_eq_one χ hm', Units.val_one, one_mul]
    dsimp only
    simp_rw [hF]
    refine ⟨integrable_const _, ?_⟩
    rw [RootData.cDen, hi, Finset.prod_empty, one_mul, integral_const, probReal_univ, one_smul]
    rfl

end PolynomialComposition

end Langlands.BaseChange.Unitary.PrincipalSeries
