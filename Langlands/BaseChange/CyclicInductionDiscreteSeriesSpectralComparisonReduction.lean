import Langlands.BaseChange.CyclicInductionDiscreteSeriesFibreTraceIdentityStatement
import Langlands.Automorphic.Unramified.InducedEulerCuspidalFiberProof
import Langlands.Automorphic.LocalArithmeticTransport
import Langlands.Automorphic.CuspidalUnitaryLocalGenericity
import Langlands.Automorphic.CuspidalUnitaryLocalUnitarityProof
import Langlands.Automorphic.Unramified.WeakInductionUniqueness
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.Representation.Category.UniverseLift
import Langlands.Representation.EquivalencePullback
import Langlands.Representation.Whittaker.Transport
import Langlands.Representation.Unitary.Restriction
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationReduction
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor

/-!
# The Galois-averaged trace identity from the trace identity on Hecke fibres

This module deduces `CyclicInductionDiscreteSeriesSpectralComparisonStatement` from
`CyclicInductionDiscreteSeriesFibreTraceIdentityStatement` and
`Langlands.Automorphic.Unramified.InducedEulerCuspidalFiberStatement`, following
Henniart–Herb (1995), §8.11. The fibre of `T` is specified by induced Euler data: the cuspidal
representations over `L` whose induced Euler polynomials agree with those of `T` at almost every
place of `K` are the Galois conjugates of `T`. There is at most one cuspidal representation over
`K` that is a weak automorphic induction of these data. The sum over `j < d` of the traces of
`τ ∘ GL(σ₀^j)` equals the order of the stabilizer of the class of `T` times the sum, over the
distinct Galois conjugate classes of `T`, of their traces at `w₀`. Since `InducedEulerCuspidalFiberStatement` is proved
(`Langlands.Automorphic.Unramified.inducedEulerCuspidalFiber`), the module concludes with
`CyclicInductionDiscreteSeriesSpectralComparisonReductionStatement`: the fibre trace identity
alone implies the target statement. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands NumberField IsDedekindDomain
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Automorphic
open Langlands.Unramified
open scoped TensorProduct FiniteExtension
open Langlands.Global.CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

universe u v uV uW

local instance reductionRationalAddCommGroup (M : Type) [Field M] [NumberField M] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions M n) :=
  Submodule.addCommGroup _
local instance reductionContinuousAddCommGroup (M : Type) [Field M] [NumberField M] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions M n) :=
  Submodule.addCommGroup _
local instance reductionSmoothAddCommGroup (M : Type) [Field M] [NumberField M] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions M n) :=
  Submodule.addCommGroup _
local instance reductionFormsAddCommGroup (M : Type) [Field M] [NumberField M] (n : ℕ) :
    AddCommGroup (AutomorphicForms M n) :=
  Submodule.addCommGroup _
local instance reductionLocalSpaceAddCommGroup {M : Type} [Field M] [NumberField M]
    {n : ℕ} {v : Langlands.Global.FinitePlace M} (A : LocalRealization M n v) :
    AddCommGroup A.Space :=
  Submodule.addCommGroup _


/-! ## Sums over a group along an orbit -/

section OrbitSum

variable {G : Type*} [Group G] [Fintype G] {X : Type*} [MulAction G X] {I : Type*}

/-- If `y : I → X` is injective with image the orbit of `x`, and `c g` is the index of `g • x`,
then summing `F (c g)` over `G` counts every index as often as the stabilizer of `x` has
elements. -/
theorem sum_comp_orbitIndex [Fintype I] (x : X) (y : I → X) (hy : Function.Injective y)
    (c : G → I) (hc : ∀ g : G, y (c g) = g • x) (hsurj : ∀ i, ∃ g : G, y i = g • x)
    (F : I → ℂ) :
    ∑ g, F (c g) = (Nat.card (MulAction.stabilizer G x) : ℂ) * ∑ i, F i := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ c (fun g => F (c g)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfib : ∀ g ∈ Finset.univ.filter (fun g => c g = i), F (c g) = F i :=
    fun g hg => by rw [(Finset.mem_filter.mp hg).2]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
  congr 1
  obtain ⟨g₀, hg₀⟩ := hsurj i
  have key : ∀ g, c g = i ↔ g₀⁻¹ * g ∈ MulAction.stabilizer G x := by
    intro g
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, ← hc, ← hg₀]
    exact hy.eq_iff.symm
  have hcard : (Finset.univ.filter fun g => c g = i).card =
      (Finset.univ.filter fun g => g ∈ MulAction.stabilizer G x).card :=
    Finset.card_equiv (Equiv.mulLeft g₀⁻¹) (fun g => by simp [key])
  rw [hcard, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

/-- If `σ` generates `G` (of order `d = Nat.card G`), `y : I → X` is injective with image the
orbit of `x`, and `H j = F i` whenever `y i = σ^{-j} • x`, then `∑_{j<d} H j` counts every
`F i` as often as the stabilizer of `x` has elements. -/
theorem sum_pow_inv_orbitIndex [Fintype I] {d : ℕ} (σ : G) (hσ : orderOf σ = d)
    (hcard : Nat.card G = d) (x : X) (y : I → X) (hy : Function.Injective y)
    (hsurj : ∀ i, ∃ g : G, y i = g • x) (hall : ∀ g : G, ∃ i, y i = g • x)
    (F : I → ℂ) (H : Fin d → ℂ)
    (hH : ∀ (j : Fin d) i, y i = (σ ^ (j : ℕ))⁻¹ • x → H j = F i) :
    ∑ j, H j = (Nat.card (MulAction.stabilizer G x) : ℂ) * ∑ i, F i := by
  choose c hc using hall
  let e : Fin d → G := fun j => (σ ^ (j : ℕ))⁻¹
  have he : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j k hjk => Fin.ext ?_, ?_⟩
    · have h : σ ^ (j : ℕ) = σ ^ (k : ℕ) := inv_injective hjk
      exact pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, hσ]; exact j.2)
        (by rw [Set.mem_Iio, hσ]; exact k.2) h
    · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
  rw [← sum_comp_orbitIndex x y hy c hc hsurj F]
  exact Fintype.sum_bijective e he H (fun g => F (c g)) fun j => hH j (c (e j)) (hc _)

/-- The form of `sum_pow_inv_orbitIndex` used for a convergent sum `∑ a i F i = s` whose
coefficients are all equal to `a₀`. -/
theorem mul_sum_pow_inv_orbitIndex [Fintype I] {d : ℕ} (σ : G) (hσ : orderOf σ = d)
    (hcard : Nat.card G = d) (x : X) (y : I → X) (hy : Function.Injective y)
    (hsurj : ∀ i, ∃ g : G, y i = g • x) (hall : ∀ g : G, ∃ i, y i = g • x)
    {a F : I → ℂ} (a₀ : ℂ) (ha : ∀ i, a i = a₀) {s : ℂ} (hs : HasSum (fun i => a i * F i) s)
    {H : Fin d → ℂ} (hH : ∀ (j : Fin d) i, y i = (σ ^ (j : ℕ))⁻¹ • x → H j = F i) :
    a₀ * ∑ j, H j = (Nat.card (MulAction.stabilizer G x) : ℂ) * s := by
  rw [sum_pow_inv_orbitIndex σ hσ hcard x y hy hsurj hall F H hH, hs.unique (hasSum_fintype _)]
  simp only [ha, ← Finset.mul_sum]
  ring

end OrbitSum

/-! ## Transport of a `κ`-intertwiner -/

section KappaTransport

variable {F : Type u} [Field F] {N : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- A `κ`-intertwiner of `π` conjugated by an equivalence `π ≃ π'` is a `κ`-intertwiner of
`π'`. -/
theorem IsKappaIntertwiner.transport {κ : Fˣ →* Circle}
    {π : Representation ℂ (GeneralLinear N F) V} {π' : Representation ℂ (GeneralLinear N F) W}
    {A : Module.End ℂ V} (h : IsKappaIntertwiner κ π A) (e : π.Equiv π') :
    IsKappaIntertwiner κ π' (e.toLinearEquiv.conj A) := by
  have he : ∀ g x, e.toLinearEquiv (π g x) = π' g (e.toLinearEquiv x) := fun g x =>
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x
  have he' : ∀ g x, e.toLinearEquiv.symm (π' g x) = π g (e.toLinearEquiv.symm x) :=
    fun g x => by rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
  refine ⟨fun h0 => h.1 (e.toLinearEquiv.conj.injective (h0.trans (map_zero _).symm)),
    fun g => ?_⟩
  ext x
  have hx := LinearMap.congr_fun (h.2 g) (e.toLinearEquiv.symm x)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hx
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply, he', ← he, hx, map_smul]

end KappaTransport

/-! ## The Galois action at the unique place above `v₀` -/

section GaloisAtPlace

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  {v₀ : HeightOneSpectrum (𝓞 K)}

omit [NumberField L] in
/-- The map `id ⊗ σ` on `K_v ⊗_K L` is the same whether the identity of `K_v` is taken
`K_v`-linear or `K`-linear. -/
theorem tensorCongr_refl_apply (σK : L ≃ₐ[K] L) (y : v₀.adicCompletion K ⊗[K] L) :
    Algebra.TensorProduct.congr
        (AlgEquiv.refl : v₀.adicCompletion K ≃ₐ[v₀.adicCompletion K] _) σK y =
      Algebra.TensorProduct.congr (AlgEquiv.refl : v₀.adicCompletion K ≃ₐ[K] _) σK y := by
  induction y using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb]

variable [IsGalois K L] (w₀ : FinitePlacesAbove L v₀)
  (hw₀ : ∀ w : FinitePlacesAbove L v₀, w = w₀)

local instance galoisAtPlaceLiesOver : w₀.1.asIdeal.LiesOver v₀.asIdeal := w₀.2

/-- If `ψ : K_v ⊗_K L ≃ E` carries `id ⊗ σK` to `σ₀`, then `θ = tensorUniqueCompletion ∘ ψ⁻¹`
carries `σ₀ ^ k` to the extension of `σK ^ k` to the completion of `L` at the unique place
above `v₀`. -/
theorem tensorUniqueCompletion_symm_pow_apply {F : Type u} {E : Type v} [Field F] [Field E]
    [Algebra F E] (σ₀ : E ≃ₐ[F] E) (σK : L ≃ₐ[K] L) (ψ : v₀.adicCompletion K ⊗[K] L ≃+* E)
    (hψσ : ∀ y : v₀.adicCompletion K ⊗[K] L,
      ψ (Algebra.TensorProduct.congr
          (AlgEquiv.refl : v₀.adicCompletion K ≃ₐ[v₀.adicCompletion K] _) σK y) = σ₀ (ψ y))
    (k : ℕ) (x : E) :
    (ψ.symm.trans (tensorUniqueCompletion v₀ w₀ hw₀).toRingEquiv) ((σ₀ ^ k) x) =
      uniquePlaceCompletionAutEquiv w₀ hw₀ (σK ^ k)
        ((ψ.symm.trans (tensorUniqueCompletion v₀ w₀ hw₀).toRingEquiv) x) := by
  have h1 : ∀ x : E, (ψ.symm.trans (tensorUniqueCompletion v₀ w₀ hw₀).toRingEquiv) (σ₀ x) =
      uniquePlaceCompletionAutEquiv w₀ hw₀ σK
        ((ψ.symm.trans (tensorUniqueCompletion v₀ w₀ hw₀).toRingEquiv) x) := by
    intro x
    obtain ⟨y, rfl⟩ := ψ.surjective x
    have hy : ψ.symm (σ₀ (ψ y)) =
        Algebra.TensorProduct.congr (AlgEquiv.refl : v₀.adicCompletion K ≃ₐ[K] _) σK y := by
      rw [← hψσ, ψ.symm_apply_apply, tensorCongr_refl_apply]
    change tensorUniqueCompletion v₀ w₀ hw₀ (ψ.symm (σ₀ (ψ y))) =
      uniquePlaceCompletionAutEquiv w₀ hw₀ σK (tensorUniqueCompletion v₀ w₀ hw₀ (ψ.symm (ψ y)))
    rw [hy, ψ.symm_apply_apply]
    exact tensorUniqueCompletion_congr v₀ w₀ hw₀ σK y
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ σ₀ k, pow_succ σK k, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, h1]

end GaloisAtPlace

/-! ## Local components of Galois conjugates at the unique place -/

section ConjugateComponent

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L] [CompactSpace (AdeleQuotient L)] {r : ℕ}
  {v₀ : HeightOneSpectrum (𝓞 K)} (w₀ : FinitePlacesAbove L v₀)
  (hw₀ : ∀ w : FinitePlacesAbove L v₀, w = w₀)

local instance conjugateComponentLiesOver : w₀.1.asIdeal.LiesOver v₀.asIdeal := w₀.2

/-- If `U` is the Galois conjugate of `T` by `g` and the ring endomorphism `s` of `E` is carried
by `θ : E ≃ L_{w₀}` to the inverse of the extension of `g` to `L_{w₀}`, then the component at
`w₀` of `U` read through `θ` is that of `T` composed with `GL(s)`. -/
theorem nonempty_equiv_presentationComponentVia_of_galoisConjugate {E : Type v} [Field E]
    (θ : E ≃+* w₀.1.adicCompletion L) (s : E →+* E) (g : L ≃ₐ[K] L)
    (hθ : ∀ x, θ (s x) = (uniquePlaceCompletionAutEquiv w₀ hw₀ g)⁻¹ (θ x))
    {T U : CuspidalOperatorRealization L r} (P : CuspidalSpectralPresentation.{0, 0} T)
    (Q : CuspidalSpectralPresentation.{0, 0} U) (h : T.isoClass.IsGaloisConjugate g U.isoClass)
    (hP : (P.localComponent w₀.1).IsIrreducible) (hQ : (Q.localComponent w₀.1).IsIrreducible) :
    Nonempty (Representation.Equiv
      ((presentationComponentVia P w₀.1 θ).comp (Matrix.GeneralLinearGroup.map s))
      (presentationComponentVia Q w₀.1 θ)) := by
  obtain ⟨e⟩ := P.nonempty_localComponent_equiv_of_galoisConjugate w₀ Q hw₀ g h hP hQ
  refine ⟨(Langlands.Classification.QuotientHom.equivOfApplyEq _ _ fun x => ?_).trans
    (Langlands.Cohomology.HyperextAbutment.equivComp e
      (Matrix.GeneralLinearGroup.map θ.toRingHom))⟩
  simp only [presentationComponentVia, MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom]
  congr 1
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  rw [BaseChange.entrywiseAut_apply_apply, Matrix.GeneralLinearGroup.map_apply,
    Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply]
  exact hθ (x i j)

/-- With `θ = tensorUniqueCompletion ∘ ψ⁻¹`: if the component at `w₀` of `T` read through `θ` is
equivalent to `τ`, and `U` is the Galois conjugate of `T` by `σK^{-k}`, then `τ ∘ GL(σ₀^k)` is
equivalent to the component at `w₀` of `U` read through `θ`. -/
theorem nonempty_equiv_comp_pow_of_galoisConjugate {F : Type u} {E : Type v} [Field F]
    [Field E] [Algebra F E] (σ₀ : E ≃ₐ[F] E) (σK : L ≃ₐ[K] L)
    (ψ : v₀.adicCompletion K ⊗[K] L ≃+* E)
    (hψσ : ∀ y : v₀.adicCompletion K ⊗[K] L,
      ψ (Algebra.TensorProduct.congr
          (AlgEquiv.refl : v₀.adicCompletion K ≃ₐ[v₀.adicCompletion K] _) σK y) = σ₀ (ψ y))
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ (GeneralLinear (r + 1) E) W}
    {T U : CuspidalOperatorRealization L r} (P : CuspidalSpectralPresentation.{0, 0} T)
    (Q : CuspidalSpectralPresentation.{0, 0} U)
    (hP : HasIrreducibleAdmissibleComponents P) (hQ : HasIrreducibleAdmissibleComponents Q)
    (eτ : Representation.Equiv (presentationComponentVia P w₀.1
      (ψ.symm.trans (tensorUniqueCompletion v₀ w₀ hw₀).toRingEquiv)) τ)
    (k : ℕ) (h : T.isoClass.IsGaloisConjugate (σK ^ k)⁻¹ U.isoClass) :
    Nonempty (Representation.Equiv
      (τ.comp (Matrix.GeneralLinearGroup.map ((σ₀ ^ k : E ≃ₐ[F] E) : E →+* E)))
      (presentationComponentVia Q w₀.1
        (ψ.symm.trans (tensorUniqueCompletion v₀ w₀ hw₀).toRingEquiv))) := by
  have hθ : ∀ x : E, (ψ.symm.trans (tensorUniqueCompletion v₀ w₀ hw₀).toRingEquiv)
      (((σ₀ ^ k : E ≃ₐ[F] E) : E →+* E) x) =
      (uniquePlaceCompletionAutEquiv w₀ hw₀ (σK ^ k)⁻¹)⁻¹
        ((ψ.symm.trans (tensorUniqueCompletion v₀ w₀ hw₀).toRingEquiv) x) := by
    intro x
    rw [map_inv, inv_inv]
    exact tensorUniqueCompletion_symm_pow_apply w₀ hw₀ σ₀ σK ψ hψσ k x
  obtain ⟨e⟩ := nonempty_equiv_presentationComponentVia_of_galoisConjugate w₀ hw₀ _ _ _ hθ P Q
    h (hP w₀.1).1 (hQ w₀.1).1
  exact ⟨(Langlands.Cohomology.HyperextAbutment.equivComp eτ.symm _).trans e⟩

end ConjugateComponent

/-! ## At most one weak automorphic induction -/

/-- Two cuspidal representations of `GL_{n+1}` over `K` that are both arithmetic weak automorphic
inductions of the same cuspidal spectral system over `L` are isomorphic (strong multiplicity one,
through `cuspidalSpectralRigidity`). -/
theorem isoClass_eq_of_isArithmeticWeakInductionOf {K L : Type} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [CompactSpace (AdeleQuotient K)]
    [CompactSpace (AdeleQuotient L)] {n r : ℕ} {Ξ Ξ' : CuspidalOperatorRealization K n}
    (D : CuspidalSpectralPresentation.{0, 0} Ξ) (D' : CuspidalSpectralPresentation.{0, 0} Ξ')
    {T : CuspidalOperatorRealization L r} (P : CuspidalSpectralPresentation.{0, 0} T)
    (h : D.spectralSystem.IsArithmeticWeakInductionOf P.spectralSystem)
    (h' : D'.spectralSystem.IsArithmeticWeakInductionOf P.spectralSystem) :
    Ξ.isoClass = Ξ'.isoClass :=
  Langlands.Automorphic.Unramified.weakInductionUniqueness_of_cuspidalEulerConstituentRecovery.{0, 0, 0, 0}
    Langlands.Automorphic.Unramified.cuspidalSpectralRigidity.{0, 0}.2.2 K L n r Ξ.isoClass
    Ξ'.isoClass T.isoClass ⟨_, _, ⟨Ξ, D, rfl, rfl⟩, ⟨T, P, rfl, rfl⟩, h⟩
    ⟨_, _, ⟨Ξ', D', rfl, rfl⟩, ⟨T, P, rfl, rfl⟩, h'⟩


/-! ## The component at `v₀` of a cuspidal representation with unitary central character -/

section ReindexedComponent

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ}
  {Ξ : CuspidalOperatorRealization K n} (D : CuspidalSpectralPresentation.{0, 0} Ξ)
  (v : HeightOneSpectrum (𝓞 K)) {F : Type u} [Field F] (φ : v.adicCompletion K ≃+* F) {N : ℕ}
  (hn : n + 1 = N)

omit [CompactSpace (AdeleQuotient K)] in
/-- Reading `GL_{n+1}(K_v)` on `GL_N(F)` through `φ` and `n + 1 = N` is surjective. -/
theorem surjective_map_symm_comp_reindex_symm :
    Function.Surjective ((Matrix.GeneralLinearGroup.map φ.symm.toRingHom).comp
      (GeneralLinear.reindex (R := F) (finCongr hn)).symm.toMonoidHom) := by
  intro g
  refine ⟨GeneralLinear.reindex (R := F) (finCongr hn)
    (Matrix.GeneralLinearGroup.map φ.toRingHom g), ?_⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply]
  exact φ.symm_apply_apply (g i j)

/-- The reindexed component of an irreducible component is irreducible. -/
theorem isIrreducible_presentationComponentReindexed
    (h : (D.localComponent v).representation.IsIrreducible) :
    (presentationComponentReindexed D v φ hn).IsIrreducible :=
  (Langlands.CuspidalSupport.isIrreducible_comp_iff (D.localComponent v).representation _
    (surjective_map_symm_comp_reindex_symm v φ hn)).mpr h

/-- The reindexed component of a unitarizable component is unitarizable. -/
theorem isUnitarizable_presentationComponentReindexed
    (h : IsUnitarizable (D.localComponent v).representation) :
    IsUnitarizable (presentationComponentReindexed D v φ hn) :=
  IsUnitarizable.comp h ((Matrix.GeneralLinearGroup.map φ.symm.toRingHom).comp
    (GeneralLinear.reindex (R := F) (finCongr hn)).symm.toMonoidHom)

/-- Composed back with the relabelling `n + 1 = N`, the reindexed component is the component
read through `GL_{n+1}(φ⁻¹)`. -/
theorem presentationComponentReindexed_comp_reindex_apply [TopologicalSpace F]
    (hφ : Continuous φ) (hφ' : Continuous φ.symm) (g : GeneralLinear (n + 1) F) :
    ((presentationComponentReindexed D v φ hn).comp
        (GeneralLinear.reindex (R := F) (finCongr hn)).toMonoidHom) g =
      (D.localComponent v).representation (generalLinearRingEquiv φ.symm hφ' hφ g) := by
  have hg : (Matrix.GeneralLinearGroup.map φ.symm.toRingHom).comp
      (GeneralLinear.reindex (R := F) (finCongr hn)).symm.toMonoidHom
      ((GeneralLinear.reindex (R := F) (finCongr hn)).toMonoidHom g) =
      generalLinearRingEquiv φ.symm hφ' hφ g := by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
    exact Matrix.GeneralLinearGroup.ext fun i j => rfl
  exact (congrArg (D.localComponent v).representation hg :)

set_option maxHeartbeats 800000 in
/-- The component at `v` of a cuspidal representation with unitary central character and
irreducible admissible components, read on `GL_N(F)` and carried to a larger universe, is generic
after the relabelling `n + 1 = N`. -/
theorem isGeneric_presentationComponentReindexed_universeLift [TopologicalSpace F]
    (hφ : Continuous φ) (hφ' : Continuous φ.symm) (hΞ : HasUnitaryCentralCharacter Ξ)
    (hD : HasIrreducibleAdmissibleComponents D) :
    ∃ ψ' : UnitaryAdditiveCharacter F, Whittaker.IsGeneric ψ' n
      ((universeLiftRepresentation.{uV} (presentationComponentReindexed D v φ hn)).comp
        (GeneralLinear.reindex (R := F) (finCongr hn)).toMonoidHom) := by
  obtain ⟨ψ, hψ⟩ := D.exists_generic_at_completion hΞ v (hD v).1 (hD v).2
  have h1 : Whittaker.IsGeneric
      (ψ.comapSurjective φ.symm.toAddMonoidHom hφ' φ.symm.surjective) n
      ((presentationComponentReindexed D v φ hn).comp
        (GeneralLinear.reindex (R := F) (finCongr hn)).toMonoidHom) :=
    Langlands.TraceFormula.isGeneric_of_ringEquiv φ.symm hφ' hφ
      (D.localComponent v).representation _
      (presentationComponentReindexed_comp_reindex_apply D v φ hn hφ hφ') ψ hψ
  exact ⟨_, (Whittaker.isGeneric_iff_of_equiv _ _
    (Langlands.Cohomology.HyperextAbutment.equivComp
      (universeLiftEquiv.{uV} (presentationComponentReindexed D v φ hn))
      (GeneralLinear.reindex (R := F) (finCongr hn)).toMonoidHom)).mp h1⟩

end ReindexedComponent

/-! ## The deduction -/

set_option maxHeartbeats 6400000 in
/-- `CyclicInductionDiscreteSeriesSpectralComparisonStatement` follows from
`CyclicInductionDiscreteSeriesFibreTraceIdentityStatement` and
`InducedEulerCuspidalFiberStatement`. -/
theorem cyclicInductionDiscreteSeriesSpectralComparison_of_fibreTraceIdentity
    (hA : CyclicInductionDiscreteSeriesFibreTraceIdentityStatement.{u, v, uW})
    (hfib : Langlands.Automorphic.Unramified.InducedEulerCuspidalFiberStatement.{0, 0, 0}) :
    CyclicInductionDiscreteSeriesSpectralComparisonStatement.{u, v, uV, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hcyc hm K L _ _ _ _ _ σK hcycK hinf v₀ φ ψ hφ hφ'
    hψa hψσ hψ hsplit κ hκ hκker b e₀ he₀ he₀σ W _ _ τ hτI hτsq
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  have : CompactSpace (AdeleQuotient L) := compactSpace_adeleQuotient L
  have : Module.Finite K L := hcycK.1
  have : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  have : IsGalois K L := hcycK.isGalois_and_zpowers.1
  have : Subsingleton (FinitePlacesAbove L v₀) :=
    subsingleton_finitePlacesAbove_of_tensorField v₀ ψ
  let w₀ : FinitePlacesAbove L v₀ := Classical.arbitrary _
  have hw₀ : ∀ w : FinitePlacesAbove L v₀, w = w₀ := fun w => Subsingleton.elim _ _
  have hd : 0 < d := hcycK.pos
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = (r + 1) * d :=
    ⟨(r + 1) * d - 1, by
      have : 0 < (r + 1) * d := Nat.mul_pos (Nat.succ_pos r) hd
      omega⟩
  have := LocalFieldTopology.generalLinear_t2Space F ((r + 1) * d)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F ((r + 1) * d)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F ((r + 1) * d)
  have := LocalFieldTopology.generalLinear_t2Space E (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (r + 1)
  let : MeasurableSpace (GeneralLinear ((r + 1) * d) F) := borel _
  have : BorelSpace (GeneralLinear ((r + 1) * d) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
  have : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
  obtain ⟨μG, hμG, μH, hμH, T, P, hPc, ⟨eτ⟩, I, ρ, Q, hQ, a, a₀, hρinj, hQc, hQeul, hconj, ha,
    ha₀, J, Ξ, D, hD, Aop, c, hΞinj, hΞ, hid⟩ :=
    hA F E σ₀ d r hcyc K L σK hcycK hinf v₀ φ ψ hφ hφ' hψa hψσ hψ hsplit κ hκ hκker b e₀ he₀
      he₀σ W τ hτI hτsq n hn w₀ hw₀
  let : MulAction (L ≃ₐ[K] L) (CuspidalOperatorRealization.IsoClass L r) :=
    CuspidalOperatorRealization.IsoClass.galoisAction
  have hsurj : ∀ i, ∃ g : L ≃ₐ[K] L, (ρ i).isoClass = g • T.isoClass := fun i => by
    obtain ⟨g, hg⟩ := hfib K L T (ρ i) P (Q i) (hQeul i)
    exact ⟨g, (CuspidalOperatorRealization.IsoClass.isGaloisConjugate_iff g _ _).mp hg⟩
  have hall : ∀ g : L ≃ₐ[K] L, ∃ i, (ρ i).isoClass = g • T.isoClass := fun g => by
    obtain ⟨i, hi⟩ := hconj g
    exact ⟨i, (CuspidalOperatorRealization.IsoClass.isGaloisConjugate_iff g _ _).mp hi⟩
  have haall : ∀ i, a i = a₀ := fun i => by
    obtain ⟨g, hg⟩ := hsurj i
    exact ha i g ((CuspidalOperatorRealization.IsoClass.isGaloisConjugate_iff g _ _).mpr hg)
  have hcardG : Nat.card (L ≃ₐ[K] L) = d := by
    rw [IsGalois.card_aut_eq_finrank, hcycK.2.1]
  have hord : orderOf σK = d := hcycK.2.2.2.1
  have : Finite (L ≃ₐ[K] L) := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  have : Finite I := by
    choose g hg using hsurj
    refine Finite.of_injective g fun i i' h => hρinj ?_
    change (ρ i).isoClass = (ρ i').isoClass
    rw [hg i, hg i', h]
  let : Fintype I := Fintype.ofFinite I
  have hconjEq : ∀ (j : Fin d) i, (ρ i).isoClass = (σK ^ (j : ℕ))⁻¹ • T.isoClass →
      Nonempty (Representation.Equiv
        (τ.comp (Matrix.GeneralLinearGroup.map ((σ₀ ^ (j : ℕ) : E ≃ₐ[F] E) : E →+* E)))
        (presentationComponentVia (Q i) w₀.1
          (ψ.symm.trans (tensorUniqueCompletion v₀ w₀ hw₀).toRingEquiv))) := fun j i h =>
    nonempty_equiv_comp_pow_of_galoisConjugate w₀ hw₀ σ₀ σK ψ hψσ P (Q i) hPc (hQc i) eτ j
      ((CuspidalOperatorRealization.IsoClass.isGaloisConjugate_iff _ _ _).mpr h)
  have hτσ : ∀ j : Fin d, IsAdmissible
      (τ.comp (Matrix.GeneralLinearGroup.map ((σ₀ ^ (j : ℕ) : E ≃ₐ[F] E) : E →+* E))) := by
    intro j
    obtain ⟨i, hi⟩ := hall (σK ^ (j : ℕ))⁻¹
    obtain ⟨e⟩ := hconjEq j i hi
    exact isAdmissible_of_equiv e.symm (hQ i)
  have hH : ∀ (f : SchwartzBruhat (GeneralLinear (r + 1) E)) (j : Fin d) i,
      (ρ i).isoClass = (σK ^ (j : ℕ))⁻¹ • T.isoClass →
      Character.distribution μH
          (τ.comp (Matrix.GeneralLinearGroup.map ((σ₀ ^ (j : ℕ) : E ≃ₐ[F] E) : E →+* E)))
          (hτσ j) f =
        Character.distribution μH (presentationComponentVia (Q i) w₀.1
          (ψ.symm.trans (tensorUniqueCompletion v₀ w₀ hw₀).toRingEquiv)) (hQ i) f := by
    intro f j i h
    obtain ⟨e⟩ := hconjEq j i h
    exact DFunLike.congr_fun (Character.distribution_eq_of_equiv μH (hτσ j) (hQ i) e) f
  refine ⟨μG, hμG, μH, hμH, hτσ, ?_⟩
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨j₀⟩⟩
  · right
    intro φ' f hφ' hf hmatch
    obtain ⟨s, hs1, hs2⟩ := hid φ' f hφ' hf hmatch
    refine mul_left_cancel₀ ha₀ ?_
    rw [mul_sum_pow_inv_orbitIndex σK hord hcardG T.isoClass (fun i => (ρ i).isoClass) hρinj
      hsurj hall a₀ haall hs1 (hH f), hs2.unique hasSum_empty, mul_zero, mul_zero]
  · left
    have hsub : ∀ j j' : J, j = j' := fun j j' => hΞinj
      (isoClass_eq_of_isArithmeticWeakInductionOf (D j) (D j') P (hΞ j).2.2.1 (hΞ j').2.2.1)
    have hπI : (universeLiftRepresentation.{uV}
        (presentationComponentReindexed (D j₀) v₀ φ hn)).IsIrreducible :=
      (isIrreducible_universeLift_iff _).mpr
        (isIrreducible_presentationComponentReindexed (D j₀) v₀ φ hn ((hΞ j₀).2.1 v₀).1)
    have hπU : IsUnitarizable (universeLiftRepresentation.{uV}
        (presentationComponentReindexed (D j₀) v₀ φ hn)) :=
      (isUnitarizable_iff_of_equiv (universeLiftEquiv _)).mp
        (isUnitarizable_presentationComponentReindexed (D j₀) v₀ φ hn
          (cuspidalUnitaryLocalUnitarity K n (Ξ j₀) (hΞ j₀).1 (D j₀) v₀ ((hΞ j₀).2.1 v₀).1
            ((hΞ j₀).2.1 v₀).2))
    obtain ⟨ψ', hψ'⟩ := isGeneric_presentationComponentReindexed_universeLift.{u, uV} (D j₀) v₀ φ hn
      hφ hφ' (hΞ j₀).1 (hΞ j₀).2.1
    have hπ := (isAdmissible_universeLift_iff.{uV} (presentationComponentReindexed (D j₀) v₀ φ hn)).mpr
      (hD j₀)
    refine ⟨ULift.{uV} ((D j₀).localComponent v₀).Space, inferInstance, inferInstance,
      universeLiftRepresentation.{uV} (presentationComponentReindexed (D j₀) v₀ φ hn), hπ,
      (universeLiftEquiv.{uV} (presentationComponentReindexed (D j₀) v₀ φ hn)).toLinearEquiv.conj
        (Aop j₀),
      (Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) T.isoClass) : ℂ) / a₀ * c j₀,
      hπI, hπU, ⟨n, hn, ψ', hψ'⟩, IsKappaIntertwiner.transport (hΞ j₀).2.2.2 _, ?_⟩
    intro φ' f hφ' hf hmatch
    obtain ⟨s, hs1, hs2⟩ := hid φ' f hφ' hf hmatch
    have hs : s = c j₀ * twistedDistribution μG (presentationComponentReindexed (D j₀) v₀ φ hn)
        (hD j₀) (Aop j₀) φ' := by
      refine hs2.unique ?_
      apply hasSum_single j₀
      intro j hj
      exact absurd (hsub j j₀) hj
    refine mul_left_cancel₀ ha₀ ?_
    rw [mul_sum_pow_inv_orbitIndex σK hord hcardG T.isoClass (fun i => (ρ i).isoClass) hρinj
      hsurj hall a₀ haall hs1 (hH f), twistedDistribution_eq_of_equivalent μG (hD j₀) hπ
      (universeLiftEquiv.{uV} _) (Aop j₀), hs]
    field_simp

/-- The trace identity on Hecke fibres, `CyclicInductionDiscreteSeriesFibreTraceIdentityStatement`,
implies the Galois-averaged trace identity at a globalizing place,
`CyclicInductionDiscreteSeriesSpectralComparisonStatement` (Henniart–Herb, §8.11). -/
def CyclicInductionDiscreteSeriesSpectralComparisonReductionStatement : Prop :=
  CyclicInductionDiscreteSeriesFibreTraceIdentityStatement.{u, v, uW} →
    CyclicInductionDiscreteSeriesSpectralComparisonStatement.{u, v, uV, uW}

/-- The fibre trace identity implies the Galois-averaged trace identity, using the proof of
`InducedEulerCuspidalFiberStatement`. -/
theorem cyclicInductionDiscreteSeriesSpectralComparisonReduction :
    CyclicInductionDiscreteSeriesSpectralComparisonReductionStatement.{u, v, uV, uW} :=
  fun hA => cyclicInductionDiscreteSeriesSpectralComparison_of_fibreTraceIdentity hA
    Langlands.Automorphic.Unramified.inducedEulerCuspidalFiber.{0, 0, 0}

end Langlands.BaseChange
