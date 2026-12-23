import Langlands.Endoscopy.CoTempered.MixedHatTrace
import Langlands.BaseChange.TwistedCharacter.LinearIndependence
import Langlands.BaseChange.TwistedCharacter.Exactness
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Smooth.Admissibility.Extension
import Langlands.Representation.Smooth.Admissibility.FiniteLengthProof
import Langlands.Endoscopy.GLNormalizationProof
import Langlands.Endoscopy.Parameter.LocalWDInjection

/-! # The single-block normalized side from the twisted character identity on `Î_{ψ₀}` -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Filter _root_.Topology
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open MeasureTheory BaseChange HarmonicAnalysis

universe u t l g₀ u₀ v₀

namespace MixedOperators

variable {G : Type g₀} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G]
  {U : Type u₀} [AddCommGroup U] [Module ℂ U]
  {V : Type v₀} [AddCommGroup V] [Module ℂ V] {W : Type u₀} [AddCommGroup W] [Module ℂ W]
  {δ : Representation ℂ G U} {I : Representation ℂ G V} {π : Representation ℂ G W}

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
/-- The inverse of a linear equivalence intertwining `π` with its twist by `θ` intertwines the
twist of `π` with `π`. -/
theorem symm_twists {θ : G ≃* G} (A : W ≃ₗ[ℂ] W)
    (hA : ∀ g y, A (π g y) = π (θ g) (A y)) (g : G) (y : W) :
    A.symm (π (θ g) y) = π g (A.symm y) := by
  apply A.injective
  rw [A.apply_symm_apply, hA, A.apply_symm_apply]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
/-- An operator `T` intertwining an irreducible admissible `π` with its twist by `θ` is a
scalar multiple of every bijective such operator `A`. -/
theorem exists_eq_smul_of_twists {θ : G ≃* G}
    (ha : IsAdmissible π) (hi : π.IsIrreducible) (A : W ≃ₗ[ℂ] W)
    (hA : ∀ g y, A (π g y) = π (θ g) (A y)) (T : Module.End ℂ W)
    (hT : ∀ g y, T (π g y) = π (θ g) (T y)) : ∃ c : ℂ, T = c • A.toLinearMap := by
  let F : π.IntertwiningMap π :=
    (A.symm.toLinearMap ∘ₗ T).intertwiningMap_of_isIntertwiningMap π π fun g y => by
      change A.symm (T (π g y)) = π g (A.symm (T y))
      rw [hT, symm_twists A hA]
  obtain ⟨c, he, _⟩ := admissibleSchur_scalarEndomorphism π ha hi F
  refine ⟨c, LinearMap.ext fun y => ?_⟩
  have hy := congrArg (fun t : π.IntertwiningMap π => t y) he
  change A.symm (T y) = c • y at hy
  rw [← A.apply_symm_apply (T y), hy, map_smul]
  rfl

/-- The family over `Bool` with `δ` at `true` and `π` at `false`. -/
private abbrev pairCarrier (U W : Type u₀) : Bool → Type u₀ := fun b => Bool.rec W U b

private abbrev pairGroup (U W : Type u₀) [AddCommGroup U] [AddCommGroup W] :
    ∀ b, AddCommGroup (pairCarrier U W b) :=
  fun b => Bool.rec (motive := fun b => AddCommGroup (pairCarrier U W b))
    (inferInstanceAs (AddCommGroup W)) (inferInstanceAs (AddCommGroup U)) b

private abbrev pairModule (U W : Type u₀) [AddCommGroup U] [Module ℂ U] [AddCommGroup W]
    [Module ℂ W] : letI := pairGroup U W; ∀ b, Module ℂ (pairCarrier U W b) :=
  letI := pairGroup U W
  fun b => Bool.rec (motive := fun b => Module ℂ (pairCarrier U W b))
    (inferInstanceAs (Module ℂ W)) (inferInstanceAs (Module ℂ U)) b

/-- Twisted distributions of two inequivalent irreducible admissible representations with
bijective twisted operators take prescribed values on a common test function. -/
theorem exists_test_pair (μ : Measure G) [μ.IsHaarMeasure] {θ : G ≃* G} (hc : Continuous θ)
    (hθ : Function.Involutive θ) (hδ : IsAdmissible δ) (hπ : IsAdmissible π)
    (iδ : δ.IsIrreducible) (iπ : π.IsIrreducible) (hne : ¬ Nonempty (δ.Equiv π))
    (S : U ≃ₗ[ℂ] U) (A : W ≃ₗ[ℂ] W)
    (hS : ∀ g x, S (δ g x) = δ (θ g) (S x)) (hA : ∀ g y, A (π g y) = π (θ g) (A y))
    (a b : ℂ) : ∃ f : SchwartzBruhat G,
      twistedDistribution μ δ hδ S.toLinearMap f = a ∧
        twistedDistribution μ π hπ A.toLinearMap f = b := by
  let := pairGroup U W
  let := pairModule U W
  let ρ : ∀ b, Representation ℂ G (pairCarrier U W b) :=
    fun b => Bool.rec (motive := fun b => Representation ℂ G (pairCarrier U W b)) π δ b
  let T : ∀ b, Module.End ℂ (pairCarrier U W b) :=
    fun b => Bool.rec (motive := fun b => Module.End ℂ (pairCarrier U W b))
      A.toLinearMap S.toLinearMap b
  have hρ : ∀ b, IsAdmissible (ρ b) := fun b => by cases b; exacts [hπ, hδ]
  have hirr : ∀ b, (ρ b).IsIrreducible := fun b => by cases b; exacts [iπ, iδ]
  have hpair : Pairwise fun i j => ¬ Nonempty ((ρ i).Equiv (ρ j)) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact fun ⟨e⟩ => hne ⟨e.symm⟩
    · exact hne
    · exact (hij rfl).elim
  have hT : ∀ b g, T b ∘ₗ ρ b g = ρ b (θ g) ∘ₗ T b := fun b g => by
    cases b
    · exact LinearMap.ext (hA g)
    · exact LinearMap.ext (hS g)
  obtain ⟨f, hf⟩ := exists_twistedDistribution_test_values μ θ
    (exists_compact_openSubgroup_symm_mem θ hc 2 (by decide) (fun g => hθ g))
    ρ hρ hirr hpair T hT (fun b => by cases b; exacts [A.injective, S.injective])
    (fun i => Bool.rec b a i)
  exact ⟨f, hf true, hf false⟩

/-- Let `0 → δ → I → π → 0` be an extension of inequivalent irreducible admissible
representations, let `S` and `A` be bijective operators on `δ` and `π` intertwining them with
their twists by a continuous involution `θ`, and let `M` be an operator on `I` intertwining `I`
with its twist whose twisted distribution, for one Haar measure, is the sum of those of `S`
and `A`. Then `M` restricts to `S` on `δ` and induces `A` on `π`. -/
theorem restrict_of_twistedDistribution (μ : Measure G) [μ.IsHaarMeasure] {θ : G ≃* G}
    (hc : Continuous θ) (hθ : Function.Involutive θ) (E : MixedTransition.Extension δ I π)
    (hδ : IsAdmissible δ) (hI : IsAdmissible I) (hπ : IsAdmissible π)
    (iδ : δ.IsIrreducible) (iπ : π.IsIrreducible) (hne : ¬ Nonempty (δ.Equiv π))
    (S : U ≃ₗ[ℂ] U) (A : W ≃ₗ[ℂ] W)
    (hS : ∀ g x, S (δ g x) = δ (θ g) (S x)) (hA : ∀ g y, A (π g y) = π (θ g) (A y))
    (M : Module.End ℂ V) (hM : ∀ g x, M (I g x) = I (θ g) (M x))
    (htr : twistedDistribution μ I hI M =
      twistedDistribution μ δ hδ S.toLinearMap + twistedDistribution μ π hπ A.toLinearMap) :
    (∀ x, M (E.j x) = E.j (S x)) ∧ ∀ x, E.q (M x) = A (E.q x) := by
  -- `A⁻¹ ∘ q ∘ M ∘ j` is an intertwiner `δ → π`, hence zero
  let F : δ.IntertwiningMap π :=
    (A.symm.toLinearMap ∘ₗ E.q.toLinearMap ∘ₗ M ∘ₗ
      E.j.toLinearMap).intertwiningMap_of_isIntertwiningMap δ π fun g x => by
        change A.symm (E.q (M (E.j (δ g x)))) = π g (A.symm (E.q (M (E.j x))))
        rw [E.j.isIntertwining, hM, E.q.isIntertwining, symm_twists A hA]
  have hF : F = 0 := by
    have := iδ
    have := iπ
    exact (Representation.IsIrreducible.bijective_or_eq_zero F).resolve_left
      fun hb => hne ⟨F.ofBijective hb⟩
  have hqMj : ∀ x, E.q (M (E.j x)) = 0 := fun x => by
    have h := congrArg (fun f : δ.IntertwiningMap π => f x) hF
    change A.symm (E.q (M (E.j x))) = 0 at h
    exact (LinearEquiv.map_eq_zero_iff A.symm).mp h
  -- the operator `S'` induced on `δ`
  have hmem : ∀ x, ∃ y, E.j y = M (E.j x) := fun x => by
    have h : M (E.j x) ∈ LinearMap.range E.j.toLinearMap := by
      rw [E.exactness]
      exact LinearMap.mem_ker.mpr (hqMj x)
    exact LinearMap.mem_range.mp h
  obtain ⟨r, hr⟩ :=
    E.j.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr E.inj)
  let S' : Module.End ℂ U := r ∘ₗ M ∘ₗ E.j.toLinearMap
  have hjS' : ∀ x, E.j (S' x) = M (E.j x) := fun x => by
    obtain ⟨y, hy⟩ := hmem x
    change E.j (r (M (E.j x))) = M (E.j x)
    rw [← hy]
    exact congrArg E.j (LinearMap.congr_fun hr y)
  have hS'tw : ∀ g x, S' (δ g x) = δ (θ g) (S' x) := fun g x => E.inj (by
    rw [hjS', E.j.isIntertwining, hM, ← hjS', E.j.isIntertwining])
  obtain ⟨c, hcS⟩ := exists_eq_smul_of_twists hδ iδ S hS S' hS'tw
  -- the operator `A'` induced on `π`
  obtain ⟨s, hs⟩ :=
    E.q.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr E.surj)
  let A' : Module.End ℂ W := E.q.toLinearMap ∘ₗ M ∘ₗ s
  have hqA' : ∀ v, E.q (M v) = A' (E.q v) := fun v => by
    have hk : v - s (E.q v) ∈ LinearMap.range E.j.toLinearMap := by
      rw [E.exactness, LinearMap.mem_ker, map_sub]
      have h := LinearMap.congr_fun hs (E.q v)
      rw [LinearMap.comp_apply, LinearMap.id_apply] at h
      rw [Representation.IntertwiningMap.coe_toLinearMap] at h ⊢
      rw [h, sub_self]
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hk
    rw [Representation.IntertwiningMap.coe_toLinearMap] at hy
    have hv : v = s (E.q v) + E.j y := by rw [hy]; abel
    change E.q (M v) = E.q (M (s (E.q v)))
    conv_lhs => rw [hv]
    rw [map_add, map_add, hqMj, add_zero]
  have hA'tw : ∀ g w, A' (π g w) = π (θ g) (A' w) := fun g w => by
    obtain ⟨v, rfl⟩ := E.surj w
    rw [← E.q.isIntertwining, ← hqA', hM, E.q.isIntertwining, hqA']
  obtain ⟨c', hcA⟩ := exists_eq_smul_of_twists hπ iπ A hA A' hA'tw
  -- additivity on the extension, and comparison of coefficients
  have hex := twistedDistribution_shortExact μ hδ hI hπ E.j E.q E.inj E.surj E.exactness
    (c • S.toLinearMap) M (c' • A.toLinearMap)
    (LinearMap.ext fun x => by rw [← hcS]; exact (hjS' x).symm)
    (LinearMap.ext fun v => by rw [← hcA]; exact hqA' v)
  rw [twistedDistribution_smul, twistedDistribution_smul, htr] at hex
  obtain ⟨f₁, h₁S, h₁A⟩ := exists_test_pair μ hc hθ hδ hπ iδ iπ hne S A hS hA 1 0
  obtain ⟨f₂, h₂S, h₂A⟩ := exists_test_pair μ hc hθ hδ hπ iδ iπ hne S A hS hA 0 1
  have e₁ := LinearMap.congr_fun hex f₁
  have e₂ := LinearMap.congr_fun hex f₂
  simp only [LinearMap.add_apply, LinearMap.smul_apply, h₁S, h₁A, h₂S, h₂A, smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add] at e₁ e₂
  refine ⟨fun x => ?_, fun v => ?_⟩
  · rw [← hjS', hcS, ← e₁, one_smul]
    rfl
  · rw [hqA', hcA, ← e₂, one_smul]
    rfl

/-- Two representatives of one L-class have the same trace at every point. -/
theorem trace_eq_of_lClassOf_eq {k : LocalKind} {H : Type*} [Group H] [TopologicalSpace H]
    {N : ℕ} {φ φ' : LRep k H N} (h : lClassOf φ = lClassOf φ') (t : LSource k H) :
    Matrix.trace (φ.val t).val = Matrix.trace (φ'.val t).val := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  have e : φ'.val t = g * φ.val t * g⁻¹ := by rw [hg t, mul_inv_cancel_right]
  rw [e, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]

section Single

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- For a single mixed block `X k = φ₀ ⊠ S₂`, the representations attached to the diagonal
restriction `ψ₀ᴬ` and to the swapped block `ψ̂₀` are inequivalent: at the point `(1, -1)` of
`W_E × SL₂(ℂ)` the L-parameter of `ψ₀ᴬ` has trace `dim X k` and the L-parameter of `ψ̂₀` has
trace `-2 e`, where `e = dim φ₀ > 0`. -/
theorem not_equiv_single {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
    {ψW : AdditiveCharacter F E}
    {c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))}
    (hcf : Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c)
    {d : Fin 1 → ℕ} {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)} {k : Fin 1}
    (hX : Shape (X k))
    (tgt : ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (X j)))
    (sub : ArthurRow.{u,t,l} σ hσ ψW c
      (Function.update (fun j => swapRep (X j)) k (diagonalA (X k)))) :
    letI := (fieldData F E).topology
    ¬ Nonempty (sub.rep.representation.Equiv tgt.rep.representation) := by
  let := (fieldData F E).topology
  rintro ⟨e⟩
  obtain ⟨φs, hφs, As, hAs, ⟨es⟩⟩ := sub.parameter
  obtain ⟨φt, hφt, At, hAt, ⟨et⟩⟩ := tgt.parameter
  have hcl := (Correspondence.automorphicClassOf_eq_iff _ As At).2 ⟨(es.trans e).trans et.symm⟩
  rw [← hAs, ← hAt] at hcl
  unfold GLNormalization.onLClasses GLNormalization.artinMap at hcl
  have hl : lClassOf φs = lClassOf φt :=
    localWDClass_injective _ _ ((GLNormalization.parameterDual_involutive _).injective
      ((hcf.1 _).1 hcl))
  have htr := trace_eq_of_lClassOf_eq hl (1, -1)
  rw [hφs, hφt, Fintype.sum_subsingleton _ k, Fintype.sum_subsingleton _ k] at htr
  simp only [Function.update_self, map_one (standaloneWeilEquiv F E)] at htr
  have hs : (associatedArtinRep (diagonalA (X k))).val (1, -1) = 1 := by
    show (X k).val ((1, (artinNorm F E).diagonal 1), (artinNorm F E).diagonal 1) = 1
    rw [map_one (artinNorm F E).diagonal]
    exact map_one (X k).val
  have ht : (associatedArtinRep (swapRep (X k))).val (1, -1) = (X k).val ((1, 1), -1) := by
    show (X k).val ((1, (artinNorm F E).diagonal 1), -1) = _
    rw [map_one (artinNorm F E).diagonal]
  have hb : hX.base.val ((1, 1), -1) = 1 := hX.tempered (-1)
  have hp : Matrix.trace
      ((Index.planeRep (weilSubgroup F E) true).val ((1, 1), -1)).val = -2 := by
    show Matrix.trace ((-1 : SL₂) : Matrix (Fin 2) (Fin 2) ℂ) = -2
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_neg,
      Matrix.trace_one, Fintype.card_fin]
    norm_num
  rw [hs, ht, hX.trace, hb, hp, Units.val_one, Units.val_one, Matrix.trace_one,
    Matrix.trace_one, Fintype.card_fin, Fintype.card_fin] at htr
  have h1 : ((d k + 2 * hX.e : ℕ) : ℂ) = 0 := by
    push_cast
    rw [htr]
    ring
  have h2 : d k + 2 * hX.e = 0 := by exact_mod_cast h1
  have := hX.pos
  omega

/-- For a family over `Fin 1` the normalizer of the mixed comparison is the empty product. -/
theorem normalizer_single (lift : Option (QuadraticWeilLift F E)) (ψ : AdditiveCharacter F E)
    (μ : HaarMeasure F E) {d : Fin 1 → ℕ}
    (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin 1)
    (A : ARep nonarchimedean (weilSubgroup F E) (d k)) :
    MixedSign.normalizer lift ψ μ X k A = fun _ => 1 := by
  funext z
  have h : Finset.univ.erase k = ∅ := by
    ext j
    simp [Subsingleton.elim j k]
  rw [MixedSign.normalizer, h, Finset.prod_empty, inv_one]

end Single

end MixedOperators

/-- The single-block normalized side of the mixed comparison follows from the twisted
character identity on `Î_{ψ₀}`: the identity forces the operator it supplies to restrict to
Arthur's action on the submodule and to induce Arthur's action on the quotient, and the
constant families at that operator are the induction side. -/
theorem mixedNormalizedSingleReduction :
    MixedNormalizedSingleReductionStatement.{u,t,l} := by
  intro hhat p _ F E lift hbase ψ μ hsd d X k ε hpar hX hd σ hσ hc hlift ψW hψW c hcf
    tgt sub base h₃ h₀ ext
  let := (fieldData F E).topology
  let := (fieldData F E).valuativeRel
  let := (fieldData F E).localField
  let := (fieldData F E).generalLinearTopologicalGroup (∑ j, d j)
  let := (fieldData F E).generalLinearT2Space (∑ j, d j)
  let := (fieldData F E).generalLinearLocallyCompactSpace (∑ j, d j)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.field (∑ j, d j)
  let := borel (GeneralLinear (∑ j, d j) E.field)
  let : BorelSpace (GeneralLinear (∑ j, d j) E.field) := ⟨rfl⟩
  obtain ⟨M, hM, htr⟩ :=
    hhat lift hbase X k hpar hX hd σ hσ hc hlift ψW hψW c hcf tgt sub base h₃ h₀
  have hadm := glFiniteLengthAdmissibility (E.asPadicField (p := p)) (fieldData F E)
  have hsA : IsAdmissible sub.rep.representation := hadm _ sub.rep sub.finite
  have htA : IsAdmissible tgt.rep.representation := hadm _ tgt.rep tgt.finite
  have hIA := isAdmissible_of_extension ext.j ext.q ext.inj (fun v hv => by
      have h : v ∈ LinearMap.range ext.j.toLinearMap := by
        rw [ext.exactness]
        exact LinearMap.mem_ker.mpr hv
      exact LinearMap.mem_range.mp h)
    (SmoothRep.isSmooth _) hsA htA
  have hθc : Continuous (glTwist σ (∑ j, d j) hσ) := continuous_glTwist σ _ hσ hc
  have hθi : Function.Involutive (glTwist σ (∑ j, d j) hσ) := glTwist_involutive σ _ hσ
  obtain ⟨hsub, hquot⟩ := MixedOperators.restrict_of_twistedDistribution Measure.haar hθc hθi
    ext hsA hIA htA sub.irreducible tgt.irreducible (MixedOperators.not_equiv_single hcf hX tgt sub)
    sub.action tgt.action sub.twists tgt.twists M hM (htr hIA hsA htA Measure.haar)
  rw [MixedOperators.normalizer_single, MixedOperators.normalizer_single]
  exact ⟨{ middle := fun _ => M
           diagonal := fun _ => sub.action.toLinearMap
           reg := fun _ _ => analyticAt_const
           regSub := fun _ _ => analyticAt_const
           normalized := hM
           onQuot := hquot
           onDiag := rfl
           natural := fun x => Filter.Eventually.of_forall fun z => by
             simp only [one_smul]
             exact hsub x }⟩

end Langlands.Endoscopy.CoTempered
