import Langlands.Global.LeftCosetSemidirectNormalQuotient
import Langlands.Global.AdelicNestedRadicalHaar
import Langlands.Global.AdelicIntertwiningIntegrability
import Langlands.Global.GeneralLinearResidualBlockSwapIntegral
import Langlands.Automorphic.GeneralLinearBlockConstantTermTransitivity

/-! # Levi reduction of `GL_n` intertwining integrals

For block unipotent radicals of `GL_n` and a permutation point `w`, when the stabilizer
`V(F) ∩ wU(𝔸)w⁻¹` of the intertwining integral is the group of rational points of a coarser block
unipotent radical `N ⊆ V`, the intertwining integral over `(V(F) ∩ wU(𝔸)w⁻¹) \ V(𝔸)` is the
integral over the Levi part `V ∩ M_N` of `V`. See the paired Markdown. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField Opposite Topology
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Global.GeneralLinearIntertwiningLevi

open AdelicSubgroupPoints GeneralLinearBlockSemidirect

/-- Weights `e`, `m`, `v` on `Fin n` and a permutation `τ` such that, inside the block unipotent
radical with weights `e`, the radical with weights `v ∘ τ⁻¹` cuts out exactly the coarser block
unipotent radical with weights `m`: `m` is coarser than `e`, and at every position `(k, l)` with
`e l < e k` (the positions free in the radical of `e`) the weights `v ∘ τ⁻¹` force the entry to
vanish exactly when the weights `m` do. -/
def LeviReductionWeights {n : ℕ} (e m v : Fin n → ℤ) (τ : Equiv.Perm (Fin n)) : Prop :=
  (∀ k l, e k ≤ e l → m k ≤ m l) ∧
    ∀ k l, e l < e k → (v (τ.symm k) ≤ v (τ.symm l) ↔ m k ≤ m l)

/-- Under `LeviReductionWeights`, an element of the block unipotent group of `e` lies in the block
unipotent group of `v ∘ τ⁻¹` exactly when it lies in that of `m`. -/
theorem mem_blockUnipotentSubgroup_comp_symm_iff {n : ℕ} {A : Type*} [CommRing A]
    {e m v : Fin n → ℤ} {τ : Equiv.Perm (Fin n)} (hw : LeviReductionWeights e m v τ)
    {x : GL (Fin n) A} (hx : x ∈ blockUnipotentSubgroup A e) :
    x ∈ blockUnipotentSubgroup A (fun k => v (τ.symm k)) ↔ x ∈ blockUnipotentSubgroup A m := by
  constructor
  · intro h k l hkl
    rcases le_or_gt (e k) (e l) with h' | h'
    · exact hx k l h'
    · exact h k l ((hw.2 k l h').mpr hkl)
  · intro h k l hkl
    rcases le_or_gt (e k) (e l) with h' | h'
    · exact hx k l h'
    · exact h k l ((hw.2 k l h').mp hkl)

variable {F : Type u} [Field F] [NumberField F] {n : ℕ}

local notation "RF" => CommRingCat.of F
local notation "GLG" => Langlands.GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
set_option quotPrecheck false in
local notation "AT" => (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F (Adeles F)))

private local instance : IsAffine (GLG).X.left := isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance : LocallyOfFiniteType (GLG).X.hom :=
  haveI : Smooth (GLG).X.hom := smoothStatement (Fin n) (CommRingCat.of F)
  inferInstance

private local instance leviClosed (e m : Fin n → ℤ) :
    IsClosed (adelicPoints F GLG (leviUnipotent (Fin n) RF e m) :
      Set (AdelicGroupPoints F GLG)) :=
  isClosed_adelicPoints_leviUnipotent F e m

private local instance blockClosed (e : Fin n → ℤ) :
    IsClosed (adelicPoints F GLG (blockUnipotent (Fin n) RF e) :
      Set (AdelicGroupPoints F GLG)) :=
  isClosed_adelicPoints_blockUnipotent F e

private local instance leviLocallyCompact (e m : Fin n → ℤ) :
    LocallyCompactSpace (adelicPoints F GLG (leviUnipotent (Fin n) RF e m)) :=
  (isClosed_adelicPoints_leviUnipotent F e m).locallyCompactSpace

private local instance blockLocallyCompact (e : Fin n → ℤ) :
    LocallyCompactSpace (adelicPoints F GLG (blockUnipotent (Fin n) RF e)) :=
  (isClosed_adelicPoints_blockUnipotent F e).locallyCompactSpace

/-- Conjugation by a permutation point moves the block unipotent group of `v` to that of
`v ∘ τ⁻¹`. -/
theorem conj_mem_blockUnipotentSubgroup_iff {τ : Equiv.Perm (Fin n)} (v : Fin n → ℤ)
    {wA : AdelicGroupPoints F GLG} (hwA : pointsEquiv (Fin n) RF AT wA = permGL _ τ)
    (x : AdelicGroupPoints F GLG) :
    pointsEquiv (Fin n) RF AT (wA⁻¹ * x * wA) ∈ blockUnipotentSubgroup _ v ↔
      pointsEquiv (Fin n) RF AT x ∈ blockUnipotentSubgroup _ (fun k => v (τ.symm k)) := by
  rw [map_mul, map_mul, map_inv, hwA]
  change permGL _ τ.symm * _ * (permGL _ τ.symm)⁻¹ ∈ _ ↔ _
  exact permGL_symm_conj_mem_blockUnipotentSubgroup_iff
    (fun k => by simp only [Equiv.symm_apply_apply]) _

set_option maxHeartbeats 1600000 in
/-- **Levi reduction of a stabilizer quotient integral.** Let `V = blockUnipotent e`, let `S` be
the adelic points of the block unipotent group of `v` and `wA` a permutation point of `τ`. Under
`LeviReductionWeights e m v τ`, for a continuous `ψ` invariant under left translation by
`wA S wA⁻¹`, the integral of `ψ` over `(V(F) ∩ wA S wA⁻¹) \ V(𝔸)`, for the quotient of the Haar
measure of `V(𝔸)` normalized by `V(F)`, is the integral of `ψ` over the Levi part
`leviUnipotent e m` of `V(𝔸)`, normalized by its rational points. -/
theorem integral_stabilizerQuotient_eq_integral_levi {e m v : Fin n → ℤ}
    {τ : Equiv.Perm (Fin n)} (hw : LeviReductionWeights e m v τ)
    (V : SubgroupFunctor GLG) [IsClosed (adelicPoints F GLG V : Set (AdelicGroupPoints F GLG))]
    (hV : V = blockUnipotent (Fin n) RF e)
    (S : Subgroup (AdelicGroupPoints F GLG))
    (hS : ∀ x, x ∈ S ↔ pointsEquiv (Fin n) RF AT x ∈ blockUnipotentSubgroup _ v)
    (wA : AdelicGroupPoints F GLG) (hwA : pointsEquiv (Fin n) RF AT wA = permGL _ τ)
    (ψ : AdelicGroupPoints F GLG → ℂ) (hψc : Continuous ψ)
    (hψ : ∀ s ∈ S, ∀ y, ψ (wA * s * wA⁻¹ * y) = ψ y) :
    ∫ q, ψ ((Quotient.out q : adelicPoints F GLG V) : AdelicGroupPoints F GLG)
        ∂LeftCosetSpace.discreteQuotientMeasure
          (rationalSubgroup F GLG V ⊓
            S.comap ((MulAut.conj wA⁻¹).toMonoidHom.comp (adelicPoints F GLG V).subtype))
          ((isDiscrete_rationalSubgroup F GLG V).mono inf_le_left)
          (normalizedHaarMeasure F GLG V) =
      ∫ x, ψ ((x : adelicPoints F GLG (leviUnipotent (Fin n) RF e m)) : AdelicGroupPoints F GLG)
        ∂normalizedHaarMeasure F GLG (leviUnipotent (Fin n) RF e m) := by
  subst hV
  have hm := hw.1
  let i := normalInclusion F hm
  let j := leviInclusion F e m
  let p := leviProjection F hm
  let Γ := rationalSubgroup F GLG (blockUnipotent (Fin n) RF e)
  let ΓM := rationalSubgroup F GLG (leviUnipotent (Fin n) RF e m)
  let ΓN := rationalSubgroup F GLG (blockUnipotent (Fin n) RF m)
  have hΓ := isDiscrete_rationalSubgroup F GLG (blockUnipotent (Fin n) RF e)
  have hΓM := isDiscrete_rationalSubgroup F GLG (leviUnipotent (Fin n) RF e m)
  have hΓNd := isDiscrete_rationalSubgroup F GLG (blockUnipotent (Fin n) RF m)
  -- The normal lattice is the rational points of the coarser radical.
  have hcomap : Γ.comap i = ΓN := by
    ext y
    exact normalInclusion_mem_rationalSubgroup_iff F hm y
  have hΓN : _root_.IsDiscrete ((Γ.comap i : Subgroup _) : Set (adelicPoints F GLG
      (blockUnipotent (Fin n) RF m))) := by
    rw [hcomap]
    exact hΓNd
  have := Langlands.Automorphic.GroupSchemeFunctions.blockUnipotentRationalQuotientCompactSpace
    F e
  have := Langlands.Automorphic.GroupSchemeFunctions.blockUnipotentRationalQuotientCompactSpace
    F m
  have := leviRationalQuotientCompactSpace F hm
  have hfinN (δ : Subgroup (adelicPoints F GLG (blockUnipotent (Fin n) RF m)))
      (hδ : _root_.IsDiscrete
        (δ : Set (adelicPoints F GLG (blockUnipotent (Fin n) RF m)))) (he : δ = ΓN) :
      IsFiniteMeasure (LeftCosetSpace.haarQuotientMeasure δ hδ) := by
    subst δ
    exact rationalQuotientHaarMeasure_isFiniteMeasure F GLG (blockUnipotent (Fin n) RF m)
  have : IsFiniteMeasure (LeftCosetSpace.haarQuotientMeasure (Γ.comap i) hΓN) :=
    hfinN _ hΓN hcomap
  have : IsFiniteMeasure (LeftCosetSpace.haarQuotientMeasure ΓM hΓM) :=
    rationalQuotientHaarMeasure_isFiniteMeasure F GLG (leviUnipotent (Fin n) RF e m)
  -- Membership in the conjugated source radical, inside the target radical.
  have hconj (x : adelicPoints F GLG (blockUnipotent (Fin n) RF e)) :
      wA⁻¹ * (x : AdelicGroupPoints F GLG) * wA ∈ S ↔ p x = 1 := by
    have hx : pointsEquiv (Fin n) RF AT (x : AdelicGroupPoints F GLG) ∈
        blockUnipotentSubgroup _ e := x.property
    rw [hS, conj_mem_blockUnipotentSubgroup_iff v hwA,
      mem_blockUnipotentSubgroup_comp_symm_iff hw hx]
    exact (pointsLeviProjection_eq_one_iff RF hm _ x).symm
  have hΛΓ : ∀ h, h ∈ rationalSubgroup F GLG (blockUnipotent (Fin n) RF e) ⊓
      S.comap ((MulAut.conj wA⁻¹).toMonoidHom.comp
        (adelicPoints F GLG (blockUnipotent (Fin n) RF e)).subtype) ↔ h ∈ Γ ∧ p h = 1 := by
    intro h
    rw [Subgroup.mem_inf, Subgroup.mem_comap]
    refine and_congr Iff.rfl ?_
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv, Subgroup.coe_subtype]
    exact hconj h
  -- The integrand is invariant under the coarser radical.
  have hfN : ∀ (y : adelicPoints F GLG (blockUnipotent (Fin n) RF m))
      (x : adelicPoints F GLG (blockUnipotent (Fin n) RF e)),
      ψ ((i y * x : adelicPoints F GLG (blockUnipotent (Fin n) RF e)) :
        AdelicGroupPoints F GLG) = ψ (x : AdelicGroupPoints F GLG) := by
    intro y x
    have hs : wA⁻¹ * ((i y : adelicPoints F GLG (blockUnipotent (Fin n) RF e)) :
        AdelicGroupPoints F GLG) * wA ∈ S :=
      (hconj (i y)).mpr (leviProjection_normalInclusion F hm y)
    have h := hψ _ hs (x : AdelicGroupPoints F GLG)
    rw [← h]
    congr 1
    simp only [Subgroup.coe_mul]
    group
  have hmeas : Measurable fun x : adelicPoints F GLG (blockUnipotent (Fin n) RF e) =>
      ψ (x : AdelicGroupPoints F GLG) :=
    (hψc.comp continuous_subtype_val).measurable
  have key := LeftCosetSpace.Semidirect.normalQuotientIntegral i j p
    (leviProjection_leviInclusion F hm) (exists_normalInclusion_eq F hm)
    (leviProjection_normalInclusion F hm) (isEmbedding_normalInclusion F hm)
    (continuous_leviInclusion F) (continuous_leviProjection F hm) Γ hΓ ΓM hΓM
    (leviInclusion_mem_rationalSubgroup F) (leviProjection_mem_rationalSubgroup F hm) hΓN
    _ ((isDiscrete_rationalSubgroup F GLG _).mono inf_le_left) hΛΓ
    (fun x => ψ (x : AdelicGroupPoints F GLG)) hmeas hfN
  rw [normalizedHaarMeasure_eq_latticeNormalizedHaar,
    normalizedHaarMeasure_eq_latticeNormalizedHaar]
  exact key

set_option maxHeartbeats 1600000 in
/-- **Levi reduction of a `GL_n` intertwining integral.** Let the source radical `U` have range
`blockUnipotent v`, the target radical `V` range `blockUnipotent e`, and let `w` be the permutation
point of `τ`. Under `LeviReductionWeights e m v τ`, for a continuous `φ` left invariant under
`U(𝔸)`, the intertwining integral over `(V(F) ∩ wU(𝔸)w⁻¹) \ V(𝔸)` equals the integral of
`φ_λ(w⁻¹ x g)` over the Levi part `x ∈ leviUnipotent e m` of `V(𝔸)`, for the Haar measure giving
its rational quotient mass one. -/
theorem intertwiningIntegral_eq_integral_levi {e m v : Fin n → ℤ} {τ : Equiv.Perm (Fin n)}
    (hw : LeviReductionWeights e m v τ)
    {P U V : GroupScheme (Spec (CommRingCat.of F))}
    {p : P ⟶ GLG} (iU : U ⟶ P) (j : V ⟶ GLG)
    [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left]
    [IsAffine V.X.left] [IsClosedImmersion j.hom.hom.left]
    {K : Subgroup (AdelicGroupPoints F GLG)} (hK : IsIwasawaCompact p K)
    (hU : SubgroupFunctor.range (iU ≫ p) = blockUnipotent (Fin n) RF v)
    (hV : SubgroupFunctor.range j = blockUnipotent (Fin n) RF e)
    (hUu : IsUnipotent U) {φ : AdelicGroupPoints F GLG → ℂ}
    (hφ : IsLeftInvariantUnder F GLG (parabolicUnipotentImage F p iU) φ) (hφc : Continuous φ)
    (lam : ComplexCharacterParameter F P) (g : AdelicGroupPoints F GLG) :
    hK.intertwiningIntegral iU j (permPoint RF τ) φ lam g =
      ∫ x : adelicPoints F GLG (leviUnipotent (Fin n) RF e m),
        hK.parameterTwist φ lam ((innerAdelicPoint F GLG (permPoint RF τ))⁻¹ *
          (x : AdelicGroupPoints F GLG) * g)
        ∂normalizedHaarMeasure F GLG (leviUnipotent (Fin n) RF e m) := by
  let : IsClosed (adelicPoints F GLG (SubgroupFunctor.range j) : Set (AdelicGroupPoints F GLG)) :=
    isClosed_adelicPoints_range F GLG j
  let wA := innerAdelicPoint F GLG (permPoint RF τ)
  have hwA : pointsEquiv (Fin n) RF AT wA = permGL _ τ :=
    pointsEquiv_constantPoint_permPoint RF τ AT
  have hS : ∀ x, x ∈ parabolicUnipotentImage F p iU ↔
      pointsEquiv (Fin n) RF AT x ∈ blockUnipotentSubgroup _ v := by
    intro x
    have h : x ∈ parabolicUnipotentImage F p iU ↔
        x ∈ (SubgroupFunctor.range (iU ≫ p)).carrier AT :=
      ⟨fun ⟨u, hu⟩ => SubgroupFunctor.mem_range.mpr ⟨u, hu⟩,
        fun h => by obtain ⟨u, hu⟩ := SubgroupFunctor.mem_range.mp h; exact ⟨u, hu⟩⟩
    rw [h, hU]
    exact Iff.rfl
  let ψ : AdelicGroupPoints F GLG → ℂ := fun y => hK.parameterTwist φ lam (wA⁻¹ * y * g)
  have hψc : Continuous ψ :=
    (hK.continuous_parameterTwist hφc lam).comp
      ((continuous_const.mul continuous_id).mul continuous_const)
  have hψ : ∀ s ∈ parabolicUnipotentImage F p iU, ∀ y, ψ (wA * s * wA⁻¹ * y) = ψ y := by
    intro s hs y
    have hre : wA⁻¹ * (wA * s * wA⁻¹ * y) * g = s * (wA⁻¹ * y * g) := by group
    change hK.parameterTwist φ lam (wA⁻¹ * (wA * s * wA⁻¹ * y) * g) =
      hK.parameterTwist φ lam (wA⁻¹ * y * g)
    rw [hre]
    unfold IsIwasawaCompact.parameterTwist
    obtain ⟨u, rfl⟩ := hs
    rw [hφ _ ⟨u, rfl⟩]
    exact congrArg (φ (wA⁻¹ * y * g) * ·) (hK.heightPower_unipotent_mul hUu iU lam u _)
  exact integral_stabilizerQuotient_eq_integral_levi hw (SubgroupFunctor.range j) hV
    (parabolicUnipotentImage F p iU) hS wA hwA ψ hψc hψ

end Langlands.Global.GeneralLinearIntertwiningLevi
