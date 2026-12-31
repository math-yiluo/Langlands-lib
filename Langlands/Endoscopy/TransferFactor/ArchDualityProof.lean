import Langlands.Endoscopy.TransferFactor.ArchDuality
import Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof
import Langlands.Endoscopy.TransferFactor.SplittingPoints
import Langlands.Endoscopy.Rigid.GerbeNormGroups
import Langlands.Endoscopy.Rigid.TorusTateNakayama.Archimedean
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence

/-! # Duality for archimedean tori via the sign cocycle -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj TensorProduct Classical

namespace Langlands.Endoscopy.TransferFactor.Arch

open GroupScheme GroupScheme.TorusPointsTensorGalois LocalDuality
open ClassFieldTheory.Local Tate groupCohomology Representation
open Rigid.ArchimedeanGalois

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
local notation "Γ" => Gal(K/F)
local notation "A" => unitsRepresentation F K

section Sign

variable [IsSepClosure F K] (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))

include hF in
private theorem nonzero_classes_eq [FiniteDimensional F K] (x y : H2 A)
    (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
  let e := (continuousToRelativeEquiv F K 2).symm.trans
    (GaloisCohomology.unitsModuleContinuousEquiv F K 2).symm.toAddEquiv
  have hx' : e x ≠ 0 := fun h => hx (e.injective (h.trans (map_zero e).symm))
  have hy' : e y ≠ 0 := fun h => hy (e.injective (h.trans (map_zero e).symm))
  apply e.injective
  apply (Rigid.IsLocalInvariant.archimedean (K := K) hF).injective
  simp only [ite_eq_right hx', ite_eq_right hy']

private theorem sign_nonzero (e : F ≃+* ℝ) (a : cocycles₂ A)
    (ha : ∀ σ τ : Γ, a (σ, τ) = if σ = 1 ∨ τ = 1 then 0 else Additive.ofMul (-1 : Kˣ)) :
    H2π A a ≠ 0 := by
  intro hz
  obtain ⟨c, hc⟩ := (H2π_eq_zero_iff a).mp hz
  let s : Γ := conj e
  have hs : s ≠ 1 := conj_ne_one e
  have hss : s * s = 1 := conj_mul_self e
  have h1 := congrFun hc (1, 1)
  have h2 := congrFun hc (s, s)
  simp only [d₁₂_hom_apply, one_mul, map_one, Module.End.one_apply, sub_self, zero_add,
    hss, ha, hs, or_self, ite_true, ite_false] at h1 h2
  rw [h1, sub_zero] at h2
  apply mul_conj_ne_neg_one e (c s).toMul.val
  rw [mul_comm]
  exact congrArg (fun z : Additive Kˣ => (z.toMul : K)) h2

include hF in
/-- The normalized two-cocycle with the sign on pairs of nonidentity elements
is a Tate class. For a complex field this gives the zero class. -/
private theorem exists_sign_class [FiniteDimensional F K] [Fintype Γ] :
    ∃ a : cocycles₂ A, IsTateClass A (H2π A a) ∧
      ∀ σ τ : Γ, a (σ, τ) = if σ = 1 ∨ τ = 1 then 0 else Additive.ofMul (-1 : Kˣ) := by
  let w : A := Additive.ofMul (-1 : Kˣ)
  have hw (σ : Γ) : (A).ρ σ w = w := by
    apply Additive.toMul.injective
    apply Units.ext
    exact (map_neg σ 1).trans (congrArg Neg.neg (map_one σ))
  let a : cocycles₂ A := ⟨fun p => if p.1 = 1 ∨ p.2 = 1 then 0 else w, by
    rw [mem_cocycles₂_iff]
    intro σ τ υ
    rcases hF with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · rcases eq_one_or_eq_conj e σ with rfl | rfl <;>
        rcases eq_one_or_eq_conj e τ with rfl | rfl <;>
        rcases eq_one_or_eq_conj e υ with rfl | rfl <;>
        simp only [conj_mul_self, conj_ne_one, one_mul, mul_one, true_or, or_true, or_self,
          ite_true, ite_false, hw, map_zero, add_zero, zero_add]
    · rw [eq_one_of_complex e σ, eq_one_of_complex e τ, eq_one_of_complex e υ]
      simp only [one_mul, or_self, ite_true, map_zero]⟩
  refine ⟨a, Rigid.isTateClass_of_card_le_two _ _ (Rigid.card_le_two_of_archimedean hF)
    (ModuleCat.isZero_iff_subsingleton.mpr (finiteRelativeH1Vanishing F K)) ?_, fun _ _ => rfl⟩
  intro h2
  have hn : H2π A a ≠ 0 := by
    rcases hF with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact sign_nonzero F K e a (fun _ _ => rfl)
    · obtain ⟨σ, hσ, _⟩ := (Nat.card_eq_two_iff' (1 : Γ)).mp h2
      exact (hσ (eq_one_of_complex e σ)).elim
  refine ⟨addOrderOf_eq_prime ?_ hn, fun y => ?_⟩
  · rw [two_nsmul, ← eq_neg_iff_add_eq_zero]
    exact nonzero_classes_eq F K hF _ _ hn (neg_ne_zero.mpr hn)
  · by_cases hy : y = 0
    · exact ⟨0, by rw [zero_smul, hy]⟩
    · exact ⟨1, by rw [one_smul]; exact nonzero_classes_eq F K hF _ _ hy hn⟩

end Sign

variable (T : CommGroupScheme (Spec (CommRingCat.of F)))
local notation "D" => latticeRepresentation F K T
local notation "X" => cocharacterLattice (baseChanged F K T)
local notation "ρ" => torusAction F K T
local notation "P" => affinePoints T.toGrp (CommAlgCat.of F K)

private theorem extend_self (p : P) : GaloisPoint.relativeExtend F K K T.toGrp p = p := by
  change GaloisCocycle.coverMap F K K ≫ p = p
  have he : GaloisCocycle.coverMap F K K = 𝟙 _ := by
    unfold GaloisCocycle.coverMap
    rw [show IsScalarTower.toAlgHom F K K = AlgHom.id F K from AlgHom.ext fun _ => rfl]
    exact CategoryTheory.Functor.map_id _ _
  rw [he, Category.id_comp]

private theorem torsion_of_norm [Fintype Γ] (x : X) (hx : (∑ σ : Γ, ρ σ x) = 0) :
    Coinvariants.mk ρ x ∈ Submodule.torsion ℤ _ := by
  apply (Submodule.mem_torsion_iff _).mpr
  refine ⟨⟨(Fintype.card Γ : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
  change (Fintype.card Γ : ℤ) • Coinvariants.mk ρ x = 0
  have h := congrArg (Coinvariants.mk ρ) hx
  simpa only [map_sum, Coinvariants.mk_self_apply, Finset.sum_const, Finset.card_univ,
    map_zero, natCast_zsmul] using h

section Classes

variable [IsSepClosure F K] (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))

include hF in
/-- In the norm-zero cochain the only possible nonzero summand is the one
indexed by complex conjugation, at complex conjugation itself. -/
private theorem sign_eval [Fintype Γ] (a : cocycles₂ A)
    (ha : ∀ σ τ : Γ, a (σ, τ) = if σ = 1 ∨ τ = 1 then 0 else Additive.ofMul (-1 : Kˣ))
    (x : X) (σ : Γ) :
    (coefficientEvaluation F K T (normZeroCochain A D a x σ)).toMul =
      if σ = 1 then 1 else WeilGm.cocharacterValue F K T (CommGroupScheme.groupHom x) K (-1) := by
  unfold normZeroCochain
  by_cases hσ : σ = 1
  · rw [ite_eq_left hσ, Finset.sum_eq_zero, map_zero]
    · rfl
    intro τ _
    rw [ha, ite_eq_left (Or.inl hσ), TensorProduct.zero_tmul]
  rcases hF with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have h : σ = conj e := (eq_one_or_eq_conj e σ).resolve_left hσ
    rw [ite_eq_right hσ, Finset.sum_eq_single σ]
    · rw [ha, ite_eq_right (not_or.mpr ⟨hσ, hσ⟩), h, conj_mul_self, map_one,
        Module.End.one_apply, ← Splitting.eval_eq]
      apply Over.OverMorphism.ext
      rw [coefficientEvaluation_tmul_left, Splitting.eval_left]
    · intro τ _ ht
      have hτ : τ = 1 := (eq_one_or_eq_conj e τ).resolve_right (h ▸ ht)
      rw [ha, ite_eq_left (Or.inr hτ), TensorProduct.zero_tmul]
    · simp
  · exact (hσ (eq_one_of_complex e σ)).elim

include hF in
/-- The separable closure is itself a finite splitting field. Applying the tensor
and splitting isomorphisms there identifies every lift of a torsion class. -/
private theorem class_map [Fintype Γ] [FiniteDimensional F K] (hT : IsTorus T.toGrp)
    (hs : IsSplitTorus (baseChanged F K T).toGrp) :
    ∃ d : TorusH1 F K T ≃* TorusClasses F K T, IsTorusClassMap F K T d := by
  have : Module.Free IntegralScalar.{u} D := latticeRepresentation_free F K T hs
  have : Module.Finite IntegralScalar.{u} D :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F K T hs
  obtain ⟨a, ht, ha⟩ := exists_sign_class F K hF
  obtain ⟨_, b, hb, _⟩ := finiteTensor freeTensorCup normZeroCocycle Γ A D _ ht
  obtain ⟨s, hs', _⟩ := torusSplitting F K K T hT hs
  let d : TorusClasses F K T ≃* TorusH1 F K T := b.toMultiplicative.trans s
  have hd (ξ : TorusClasses F K T) (x : X) (hx : Coinvariants.mk ρ x = ξ.toAdd.val) :
      (∑ σ : Γ, ρ σ x) = 0 ∧
      ∃ (z : TwistedConjugacy.Cocycle Γ P) (hz : IsLocallyConstant z.val),
        lcClass z hz = d ξ ∧ ∀ σ, z.val σ = if σ = 1 then 1 else
          WeilGm.cocharacterValue F K T (CommGroupScheme.groupHom x) K (-1) := by
    obtain ⟨hn, z, hz, he⟩ := hb a rfl ξ.toAdd x hx
    obtain ⟨c, hc, hσ, hy⟩ := hs' z
    refine ⟨hn, c, hc, ?_, ?_⟩
    · rw [he] at hy
      exact hy.symm
    intro σ
    have hr : σ.restrictNormal K = σ := AlgEquiv.ext fun t => σ.restrictNormal_commutes K t
    rw [hσ, extend_self, hr, show z σ = _ from congrFun hz σ]
    exact sign_eval F K T hF a ha x σ
  refine ⟨d.symm, ?_⟩
  intro κ y v
  change onCoinvariants ρ κ (ofAdd (d.symm y).toAdd.val) = v ↔ _
  constructor
  · obtain ⟨x, hx⟩ := Coinvariants.mk_surjective ρ (d.symm y).toAdd.val
    obtain ⟨hn, hz⟩ := hd _ x hx
    rw [d.apply_symm_apply] at hz
    rw [← hx]
    exact fun hv => ⟨inferInstance, x, hn, hv, hz⟩
  · rintro ⟨i, x, hn, hv, z, hz, rfl, hval⟩
    have hn' : (∑ σ : Γ, ρ σ x) = 0 := by
      have hi : i = (inferInstance : Fintype Γ) := Subsingleton.elim _ _
      cases hi
      exact hn
    let ξ : TorusClasses F K T := ofAdd ⟨Coinvariants.mk ρ x, torsion_of_norm F K T x hn'⟩
    obtain ⟨_, c, hc, hy, he⟩ := hd ξ x rfl
    have heq : c = z := Subtype.ext (funext fun σ => (he σ).trans (hval σ).symm)
    subst c
    rw [hy, d.symm_apply_apply]
    exact hv

include hF in
private theorem duality_at (hT : IsTorus T.toGrp) : TorusDualityAt F K T := by
  have : FiniteDimensional F K := Rigid.finiteDimensional_of_archimedean hF
  let : Fintype Γ := Fintype.ofFinite _
  have hs := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) T hT
  have := hs.finite_cocharacterLattice
  obtain ⟨d, hd⟩ := class_map F K T hF hT hs
  obtain ⟨ht, hπ, r, hr⟩ := componentDuality ρ
  refine ⟨Finite.of_injective d d.injective, hπ, ⟨d, hd, ?_⟩, ?_⟩
  · intro d' hd'
    apply MulEquiv.ext
    intro y
    have : NeZero ((Monoid.exponent (TorusClasses F K T) : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    apply (CommGroup.forall_apply_eq_apply_iff (TorusClasses F K T) (M := ℂ)).mp
    intro χ
    obtain ⟨κ, rfl⟩ := torsionRestriction_surjective ρ χ
    exact (hd' κ y _).mpr ((hd κ y _).mp rfl)
  · let e : Components ρ ≃* (TorusH1 F K T →* ℂˣ) := r.trans d.symm.monoidHomCongrLeft
    have he : IsTorusDuality F K T e := by
      intro κ y v
      change r (component ρ κ) (d y) = v ↔ _
      rw [hr]
      exact hd κ y v
    refine ⟨e, he, ?_⟩
    intro e' he'
    apply MulEquiv.ext
    intro c
    have hsurj : Function.Surjective (component ρ) := QuotientGroup.mk'_surjective _
    obtain ⟨κ, rfl⟩ := hsurj c
    exact MonoidHom.ext fun y => (he' κ y _).mpr ((he κ y _).mp rfl)

end Classes

section Functoriality

variable (U : CommGroupScheme (Spec (CommRingCat.of F))) (f : T ⟶ U)

/-- A sign representative maps to a sign representative with the same value
whenever the two fixed characters are related by pullback. -/
theorem hasSignValue_torusH1Map {κ : fixedDual ρ} {κU : fixedDual (torusAction F K U)}
    (hp : IsDualPullback F K f κ κU) {y : TorusH1 F K T} {v : ℂˣ}
    (hv : HasSignValue F K T κ y v) : HasSignValue F K U κU (torusH1Map F K f y) v := by
  obtain ⟨i, x, hx, hv, z, hz, rfl, he⟩ := hv
  let g := CommGroupScheme.postcompose ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f)
    (Gm (Spec (CommRingCat.of K)))
  let a := affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)
  refine ⟨i, g x, ?_, (hp x).symm.trans hv, mapCocycle a (affinePointsTarget_smul f) z,
    hz.comp a, (torusH1Map_lcClass_eq_mapCocycle f z hz).symm, ?_⟩
  · have hg (σ : Γ) : torusAction F K U σ (g x) = g (ρ σ x) :=
      cocharacterLattice.galoisRepresentation_postcompose F K f σ x
    simp only [hg, ← map_sum, hx, map_zero]
  intro σ
  change a (z.val σ) = _
  rw [he]
  split
  · exact map_one _
  exact (cocharacterValue_comp_baseChange f x (-1)).symm

private theorem descent (dU : TorusDualityAt F K U) : SignDescentAt F K T U f := by
  obtain ⟨e, he, _⟩ := dU.2.2.2
  intro κ κU hp y v w hv hw
  exact ((he κU _ _).mpr (hasSignValue_torusH1Map F K T U f hp hv)).symm.trans
    ((he κU _ _).mpr hw)

private theorem naturality (dT : TorusDualityAt F K T) (dU : TorusDualityAt F K U)
    (hdesc : SignDescentAt F K T U f) : TorusNaturalityAt F K T U f := by
  obtain ⟨eT, heT, uniqueT⟩ := dT.2.2.2
  obtain ⟨eU, heU, uniqueU⟩ := dU.2.2.2
  let p : Components (torusAction F K U) →* Components ρ :=
    eT.symm.toMonoidHom.comp ((MonoidHom.compHom' (torusH1Map F K f)).comp eU.toMonoidHom)
  have hp (c : Components (torusAction F K U)) :
      eT (p c) = (eU c).comp (torusH1Map F K f) := eT.apply_symm_apply _
  refine ⟨p, ⟨?_, ?_⟩, ?_⟩
  · intro κU
    obtain ⟨κ, hκ⟩ := exists_isDualPullback f κU
    refine ⟨κ, hκ, eT.injective ?_⟩
    rw [hp]
    apply MonoidHom.ext
    intro y
    exact (hdesc κ κU hκ y _ _ ((heT κ y _).mp rfl)
      ((heU κU (torusH1Map F K f y) _).mp rfl)).symm
  · intro eT' eU' heT' heU'
    rw [uniqueT eT' heT', uniqueU eU' heU']
    exact hp
  · intro q hq
    exact MonoidHom.ext fun c => eT.injective ((hq.2 eT eU heT heU c).trans (hp c).symm)

end Functoriality

/-- Archimedean Tate–Nakayama duality and naturality with the sign normalization. -/
theorem torusDuality : TorusDualityStatement.{u} := by
  intro F K _ _ _ _ _ hF T hT
  have dT := duality_at F K T hF hT
  refine ⟨dT, ?_⟩
  intro U hU f
  have dU := duality_at F K U hF hU
  have hd := descent F K T U f dU
  exact ⟨naturality F K T U f dT dU hd, hd⟩

end Langlands.Endoscopy.TransferFactor.Arch
