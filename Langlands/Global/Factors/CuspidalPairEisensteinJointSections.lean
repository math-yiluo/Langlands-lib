import Langlands.Global.Factors.CuspidalPairEisensteinJointSectionFinite
import Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalSection

/-! # Joint local sections of cuspidal-pair sections

Let `φ` be a section of the cuspidal pair `(T, T')` on `GL_{r+t+2}(𝔸_F)` and `S` a finite set of
finite places. This module expresses the height-twisted section near a base point `h`, as a
function of local matrices `y = (y_v)_{v ∈ S}` and archimedean matrices `g = (g_i)_i` at all
infinite places, as a finite sum of products: a determinant twist at the places of `S`, and the
joint transport, at the archimedean parameters, of tensors built from Shahidi source sections
at the places of `S` and `K`-finite induced vectors at the infinite places
(`JointLocalSectionsStatement`, proved as `jointLocalSections`). This is the description of
`K`-finite sections in the compact picture used by Mœglin–Waldspurger (1989, §II.1,
pp. 643–644), restricted to the places of `S` and the infinite places as at the opening of
§III.1 (pp. 649–650).

The coefficient vectors of the joint transport lie in `PairFinite T (dualRealization T') ⊗ ⨂_i V_i`,
where `PairFinite` is the tensor product of the finite parts of the two cusp-form realizations;
the linear maps `Λ_j` send the tensor of the local source values at `S` into `PairFinite`. The
finite components of the cusp forms away from `S` are part of these coefficients.

The general expansion results `exists_jointTransport_expansion_of_family` and
`exists_jointTransport_entries` are stated for an arbitrary joint realization `Θ` over a finite
family of archimedean fields. -/

noncomputable section

universe u w

open scoped TensorProduct Manifold ContDiff Classical Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

section Assembly

open Langlands.Archimedean Langlands.GeneralLinear Stages

attribute [local instance] leviCoefficientsAddCommGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)]
  {N : ℕ} {B : BlockShape N} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {π : ∀ i, Blocks (𝕜 i) B}

/-- **Joint transport expansion along a family of coefficient vectors.** Let `G y` be functions
on `∏_i GL_N(𝕜 i)`, indexed by `y`, whose values at `p k` (`p` parabolic, `k` unitary at every
place) are `χ_s(m_p) Σ_a c_a(k) Θ(L_a(U y))(m_p)`, where the coefficients `c_a` are smooth in
each place and right `K`-finite, and the joint coefficients `L_a(U y)` lie in
`W ⊗ ⨂_i V_i` for compact-stable finite-dimensional `V_i`. Then the `G y` are finite sums of
joint transports whose `W`-components are linear maps of `U y`. -/
theorem exists_jointTransport_expansion_of_family
    {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)} (hΘ : IsJointRealization Θ)
    (κ : ∀ i, LeviTensor.CompactFactor (𝕜 i) N) (s : ι → Fin B.length → ℂ)
    (V : ∀ i, Submodule ℂ (LeviCoefficients (π i))) [∀ i, FiniteDimensional ℂ (V i)]
    (hV : ∀ i q, ∀ v ∈ V i, compactAction (π i) q v ∈ V i)
    {α : Type*} [Fintype α] (c : α → (∀ i, Langlands.GeneralLinear N (𝕜 i)) → ℂ)
    (hc_smooth : ∀ a z i, ContMDiff (matrixModel (𝕜 i) N) 𝓘(ℝ, ℂ) ∞
      fun x => c a (Function.update z i x))
    (hc_fin : ∀ a, FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      fun k : (∀ i, unitaryCompact (𝕜 i) N) =>
        fun g : (∀ i, Langlands.GeneralLinear N (𝕜 i)) => c a fun i => g i * k i)))
    {X : Type*} [AddCommGroup X] [Module ℂ X] (L : α → X →ₗ[ℂ] JointCoefficients W π)
    {Y : Type*} (U : Y → X)
    (hL : ∀ a y, L a (U y) ∈
      LinearMap.range (LinearMap.lTensor W (PiTensorProduct.map fun i => (V i).subtype)))
    (G : Y → (∀ i, Langlands.GeneralLinear N (𝕜 i)) → ℂ)
    (hG : ∀ y (p : ∀ i, B.parabolic (𝕜 i)) (k : ∀ i, unitaryCompact (𝕜 i) N),
      G y (fun i => (p i : Langlands.GeneralLinear N (𝕜 i)) * k i) =
        (∏ i, inducingCharacter B (s i) (B.leviProjection (𝕜 i) (p i))) *
          ∑ a, c a (fun i => k i) * Θ (L a (U y)) (fun i => B.leviProjection (𝕜 i) (p i))) :
    ∃ (d : ℕ) (Λ : Fin d → X →ₗ[ℂ] W) (f : Fin d → ∀ i, inducedKFinite (π i) (s i)),
      ∀ y g, G y g =
        ∑ j, jointTransport s Θ (Λ j (U y) ⊗ₜ PiTensorProduct.tprod ℂ (f j)) g := by
  classical
  let Z := Submodule.span ℂ (Set.range U)
  let ιV := LinearMap.lTensor W (PiTensorProduct.map fun i => (V i).subtype)
  have hZ : ∀ a, ∀ z ∈ Z, L a z ∈ LinearMap.range ιV := fun a z hz =>
    (Submodule.span_le (p := (LinearMap.range ιV).comap (L a))).mpr
      (Set.range_subset_iff.mpr fun y => hL a y) hz
  have hlift : ∀ a, ∃ Λ₀ : Z →ₗ[ℂ] W ⊗[ℂ] (⨂[ℂ] i, V i), ∀ z : Z, ιV (Λ₀ z) = L a z :=
    fun a => (Module.projective_lifting_property ιV.rangeRestrict
      ((L a ∘ₗ Z.subtype).codRestrict (LinearMap.range ιV) fun z => hZ a z z.2)
      (LinearMap.surjective_rangeRestrict ιV)).imp fun Λ₀ h z =>
        congrArg Subtype.val (LinearMap.congr_fun h z)
  choose Λ₀ hΛ₀ using hlift
  let Φ : Z → (∀ i, Langlands.GeneralLinear N (𝕜 i)) → ℂ := fun u g =>
    (∏ i, inducingCharacter B (s i) (B.leviProjection (𝕜 i) (iwasawaParabolic B (g i)))) *
      ∑ a, c a (fun i => iwasawaCompact B (g i)) *
        Θ (ιV (Λ₀ a u)) (fun i => B.leviProjection (𝕜 i) (iwasawaParabolic B (g i)))
  let U' : Y → Z := fun y => ⟨U y, Submodule.subset_span ⟨y, rfl⟩⟩
  have hΦG : ∀ y g, Φ (U' y) g = G y g := fun y g => by
    have hg : (fun i => ((iwasawaParabolic B (g i) : B.parabolic (𝕜 i)) :
        Langlands.GeneralLinear N (𝕜 i)) * (iwasawaCompact B (g i) : Langlands.GeneralLinear N (𝕜 i))) =
        g := funext fun i => (iwasawa_eq B (g i)).symm
    refine Eq.trans ?_ ((congrArg (G y) hg).symm.trans
      (hG y (fun i => iwasawaParabolic B (g i)) fun i => iwasawaCompact B (g i))).symm
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun a _ =>
      congrArg (fun w => c a _ * Θ w _) (hΛ₀ a (U' y)))
  obtain ⟨d, Λ', f, hf⟩ := exists_jointTransport_expansion hΘ κ s V hV c hc_smooth hc_fin Λ₀ Φ
    (Set.range U') (by
      rintro _ ⟨y, rfl⟩ p k
      refine (hΦG y _).trans ((hG y p k).trans ?_)
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun a _ =>
        congrArg (fun w => c a _ * Θ w _) (hΛ₀ a (U' y)).symm))
  choose Λ hΛ using fun j => LinearMap.exists_extend (Λ' j)
  refine ⟨d, Λ, f, fun y g => ((hΦG y g).symm.trans (hf _ ⟨y, rfl⟩ g)).trans ?_⟩
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun w => jointTransport s Θ (w ⊗ₜ PiTensorProduct.tprod ℂ (f j)) g)
    (LinearMap.congr_fun (hΛ j) (U' y)).symm

omit [DecidableEq ι] in
/-- A finite sum of joint transports whose `W`-components are linear maps of a family
`u : β → M` is a finite sum of joint transports whose `W`-components are linear maps of single
entries `u b`. -/
theorem exists_jointTransport_entries (s : ι → Fin B.length → ℂ)
    (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) {β : Type*} [Fintype β]
    [DecidableEq β] {M : Type*} [AddCommGroup M] [Module ℂ M] {d : ℕ}
    (Λ : Fin d → (β → M) →ₗ[ℂ] W) (f : Fin d → ∀ i, inducedKFinite (π i) (s i)) :
    ∃ (d' : ℕ) (b : Fin d' → β) (Λ' : Fin d' → M →ₗ[ℂ] W)
      (f' : Fin d' → ∀ i, inducedKFinite (π i) (s i)), ∀ (u : β → M) g,
        ∑ j, jointTransport s Θ (Λ j u ⊗ₜ PiTensorProduct.tprod ℂ (f j)) g =
          ∑ j, jointTransport s Θ (Λ' j (u (b j)) ⊗ₜ PiTensorProduct.tprod ℂ (f' j)) g := by
  let E := Fintype.equivFin (Fin d × β)
  refine ⟨Fintype.card (Fin d × β), fun j => (E.symm j).2,
    fun j => Λ (E.symm j).1 ∘ₗ LinearMap.single ℂ (fun _ : β => M) (E.symm j).2,
    fun j => f (E.symm j).1, fun u g => ?_⟩
  let T : Fin d × β → ℂ := fun x => jointTransport s Θ
    (Λ x.1 (Pi.single x.2 (u x.2)) ⊗ₜ PiTensorProduct.tprod ℂ (f x.1)) g
  refine Eq.trans ?_ (E.symm.sum_comp T).symm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum, TensorProduct.sum_tmul, map_sum, Finset.sum_apply]

end Assembly

end Langlands.NormalizedIntertwining.Archimedean

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Automorphic InfinitePlaceFamily NumberField Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean ArchimedeanGL
open AdelicBlockParabolic Oneplace ArchimedeanSection

/-! ### Group-theoretic arrangement -/

/-- A parabolic element is its unipotent part times the embedding of its Levi part. -/
theorem parabolic_val_eq_unipotent_mul_levi {n : ℕ} (B : Langlands.GeneralLinear.BlockShape n)
    {R : Type*} [CommRing R] (p : B.parabolic R) :
    (p : Langlands.GeneralLinear n R) =
      ((B.unipotentPart R p : B.parabolic R) : Langlands.GeneralLinear n R) *
        B.leviEmbedding R (B.leviProjection R p) := by
  change p.val = (p * (B.leviInParabolic R (B.leviProjection R p))⁻¹).val *
    (B.leviInParabolic R (B.leviProjection R p)).val
  rw [← Subgroup.coe_mul, inv_mul_cancel_right]

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

/-- The smooth compact Iwasawa factors at the infinite places: the signed orthogonal part at a
real place and the unitary part at a complex place. -/
def placeCompactFactor (n : ℕ) : (i : Index F) → LeviTensor.CompactFactor (placeField i) n
  | .inl _ => LeviTensor.realCompactFactor n
  | .inr _ => LeviTensor.complexCompactFactor n

open Semilocal FiniteAdelicGL in
/-- Rearranging `ι_S(y) ι_∞(p κ) q k'` as `ι_∞(p) (q ((ι_S(y) k') ι_∞(κ)))` when `q` and `k'`
are trivial at the infinite places and `q` is trivial at the places of `S`. -/
theorem semilocal_jointInclusion_arrange (S : Finset (FinitePlace F))
    (y : ∀ v : S, FiniteLocalGL F (r + 1 + (t + 1)) v.1)
    (p κ : ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i))
    {q k' : AdelicGL F (r + t + 2)} (hq : AdelicGL.infinite F (r + t + 2) q = 1)
    (hk' : AdelicGL.infinite F (r + t + 2) k' = 1)
    (hqS : ∀ v ∈ S, comp F (r + t + 2) v q = 1) :
    blockSemilocal r t S y * jointInclusion (r + t + 2) (p * κ) * (q * k') =
      jointInclusion (r + t + 2) p *
        (q * (blockSemilocal r t S y * k' * jointInclusion (r + t + 2) κ)) := by
  have hb : Commute (jointInclusion (r + t + 2) p) (blockSemilocal r t S y) :=
    commute_of_finite_infinite (finite_jointInclusion _ p) (infinite_semilocalAt _ _ _)
  have hκq : Commute (jointInclusion (r + t + 2) κ) q :=
    commute_of_finite_infinite (finite_jointInclusion _ κ) hq
  have hκk : Commute (jointInclusion (r + t + 2) κ) k' :=
    commute_of_finite_infinite (finite_jointInclusion _ κ) hk'
  have hbq : Commute q (blockSemilocal r t S y) := commute_semilocalAt S hqS _
  rw [map_mul]
  calc blockSemilocal r t S y * (jointInclusion (r + t + 2) p * jointInclusion (r + t + 2) κ) *
        (q * k') =
        (blockSemilocal r t S y * jointInclusion (r + t + 2) p) *
          (jointInclusion (r + t + 2) κ * q) * k' := by simp only [mul_assoc]
    _ = (jointInclusion (r + t + 2) p * blockSemilocal r t S y) *
          (q * jointInclusion (r + t + 2) κ) * k' := by rw [← hb.eq, hκq.eq]
    _ = jointInclusion (r + t + 2) p * (blockSemilocal r t S y * q) *
          (jointInclusion (r + t + 2) κ * k') := by simp only [mul_assoc]
    _ = jointInclusion (r + t + 2) p * (q * blockSemilocal r t S y) *
          (k' * jointInclusion (r + t + 2) κ) := by rw [← hbq.eq, hκk.eq]
    _ = _ := by simp only [mul_assoc]

variable [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {φ : AdelicGL F (r + t + 2) → ℂ}

omit [CompactSpace (AdeleQuotient F)] in
/-- The expansion of `exists_jointUnitary_expansion` for the height-twisted section. -/
theorem twisted_jointUnitary_expansion {d : ℕ}
    {κ : Fin d → ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i)}
    {c : Fin d → (∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i)) → ℂ}
    (hκ : ∀ a i, κ a i ∈ unitaryCompact (placeField i) (r + t + 2))
    (hexp : ∀ κ' : ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i),
      (∀ i, κ' i ∈ unitaryCompact (placeField i) (r + t + 2)) → ∀ x,
        φ (x * jointInclusion (r + t + 2) κ') =
          ∑ a, c a κ' * φ (x * jointInclusion (r + t + 2) (κ a)))
    (s : ℂ) {κ' : ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i)}
    (hκ' : ∀ i, κ' i ∈ unitaryCompact (placeField i) (r + t + 2)) (x : AdelicGL F (r + t + 2)) :
    twisted (r := r) (t := t) φ s (x * jointInclusion (r + t + 2) κ') =
      ∑ a, c a κ' * twisted (r := r) (t := t) φ s (x * jointInclusion (r + t + 2) (κ a)) := by
  have hH : ∀ κ'' : ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i),
      (∀ i, κ'' i ∈ unitaryCompact (placeField i) (r + t + 2)) →
        heightPower F r t s (x * jointInclusion (r + t + 2) κ'') = heightPower F r t s x :=
    fun κ'' h => heightPower_mul_compact s x _ (jointInclusion_mem_standardCompact κ'' h)
  change φ _ * heightPower F r t s _ = ∑ a, c a κ' * (φ _ * heightPower F r t s _)
  rw [hH κ' hκ', hexp κ' hκ' x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hH (κ a) (hκ a), mul_assoc]

section Slices

open private Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace
  from Langlands.Global.Factors.CuspidalPairEisensteinPadicLocalSlice

open Shahidi Semilocal

attribute [local instance] Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace

attribute [local instance] leviCoefficientsAddCommGroup jointFiniteGroup

set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency true

set_option maxHeartbeats 1000000 in
/-- The height-twisted section at `ι_∞(p) x`, for parabolic elements `p` at all infinite places,
through a tensor representing the slice at `x`. -/
theorem twisted_jointInclusion_parabolic (hφ : IsSection T T' φ)
    {C₀ : FiniteRealization F (r + 1)} {C₁ : FiniteRealization F (t + 1)} {s : ℂ}
    {x : AdelicGL F (r + t + 2)} {z} (hz : RepresentsSlice C₀ C₁ φ s x z)
    (p : ∀ i : Index F, (blockShape r t).parabolic (placeField i)) :
    twisted (r := r) (t := t) φ s
        (jointInclusion (r + t + 2) (fun i => (p i : Langlands.GeneralLinear (r + t + 2)
          (placeField i))) * x) =
      (∏ i, inducingCharacter (blockShape r t) (placeParameter r t s)
        ((blockShape r t).leviProjection (placeField i) (p i))) *
        finiteSliceEvaluation C₀ C₁ z
          (jointLeviInclusion fun i => (blockShape r t).leviProjection (placeField i) (p i)) := by
  let m : JointLevi (placeField (K := F)) (blockShape r t) :=
    fun i => (blockShape r t).leviProjection (placeField i) (p i)
  let n : ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i) := fun i =>
    (((blockShape r t).unipotentPart (placeField i) (p i) : (blockShape r t).parabolic
      (placeField i)) : Langlands.GeneralLinear (r + t + 2) (placeField i))
  have hp : (fun i => (p i : Langlands.GeneralLinear (r + t + 2) (placeField i))) =
      n * fun i => (blockShape r t).leviEmbedding (placeField i) (m i) :=
    funext fun i => parabolic_val_eq_unipotent_mul_levi _ (p i)
  have hι : jointInclusion (r + t + 2)
      (fun i => (p i : Langlands.GeneralLinear (r + t + 2) (placeField i))) =
      jointInclusion (r + t + 2) n * (blockShape r t).leviEmbedding (Adeles F)
        (jointLeviInclusion m) := by
    rw [hp, map_mul, jointInclusion_leviEmbedding]
  have hn : jointInclusion (r + t + 2) n ∈ (blockShape r t).unipotentSubgroup (Adeles F) :=
    jointInclusion_mem_unipotent n fun i =>
      Subgroup.mem_map_of_mem _ ((blockShape r t).unipotentPart (placeField i) (p i)).property
  calc twisted (r := r) (t := t) φ s
        (jointInclusion (r + t + 2) (fun i => (p i : Langlands.GeneralLinear (r + t + 2)
          (placeField i))) * x) =
        twisted (r := r) (t := t) φ s (jointInclusion (r + t + 2) n *
          ((blockShape r t).leviEmbedding (Adeles F) (jointLeviInclusion m) * x)) :=
      congrArg (twisted (r := r) (t := t) φ s) ((congrArg (· * x) hι).trans (mul_assoc _ _ _))
    _ = twisted (r := r) (t := t) φ s
          ((blockShape r t).leviEmbedding (Adeles F) (jointLeviInclusion m) * x) :=
      twisted_unipotent_mul hφ s _ hn _
    _ = levFactor s (jointLeviInclusion m) * finiteSliceEvaluation C₀ C₁ z (jointLeviInclusion m) :=
      hz _
    _ = _ := congrArg (· * finiteSliceEvaluation C₀ C₁ z (jointLeviInclusion m))
      (levFactor_jointLeviInclusion s m)

variable {π : ∀ i : Index F, Blocks (placeField i) (blockShape r t)}
  (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)
  (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] (dualRealization T').placeDensityModels.subspace i)

set_option maxHeartbeats 1000000 in
/-- The joint coefficient of a multiple of a finite Levi translate of a pair tensor. -/
theorem pairDecomposition_sliceTranslate (A₀ : T.FiniteSlice)
    (A₁ : (dualRealization T').FiniteSlice) (c : ℂ) (e : FiniteLevi F (blockShape r t))
    (z : ⨂[ℂ] i, pairCarrier A₀.subspace.Space A₁.subspace.Space i) :
    pairDecomposition e₀ e₁ (sliceTensorLift A₀ A₁
        (c • sliceTranslate A₀.subspace A₁.subspace e z)) =
      c • pairDecomposition e₀ e₁ (TensorProduct.map
        (T.realization.finiteRepresentation (e (0 : Fin 2)))
        ((dualRealization T').realization.finiteRepresentation (e (1 : Fin 2)))
        (sliceTensorLift A₀ A₁ z)) :=
  (congrArg (pairDecomposition e₀ e₁)
    ((map_smul _ c _).trans (congrArg (c • ·) (sliceTensorLift_sliceTranslate A₀ A₁ e z)))).trans
    (map_smul _ c _)

set_option maxHeartbeats 2000000 in
/-- **The section at `ι_S(y) ι_∞(p k) q k'` through the joint realization.** Let `q k'` be a
factorization with `q` parabolic, trivial at the infinite places and at the places of `S`, with
Levi part `leviPair 1 e`, and `k'` in the standard maximal compact subgroup, trivial at the
infinite places. Then, for `p` parabolic and `k` unitary at every infinite place, the height-twisted
section at `ι_S(y) ι_∞(p k) q k'` is `∏_i χ_{s,i}(m_{p_i})` times
`Σ_a c_a(k) Θ(pD(lift(c_e · sliceTranslate e z_a)))(m_p)`, where the `c_a`, `κ_a` are the
coefficients and points of a unitary expansion of `φ` and `z_a` is the semilocal slice at
`k' ι_∞(κ_a)`. -/
theorem twisted_semilocal_jointInclusion (hφ : IsSection T T' φ) {A₀ : T.FiniteSlice}
    {A₁ : (dualRealization T').FiniteSlice}
    (hspan : HasFiniteSliceSpan A₀.subspace A₁.subspace φ) (S : Finset (FinitePlace F)) (s : ℂ)
    {d : ℕ} {κ : Fin d → ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i)}
    {c : Fin d → (∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i)) → ℂ}
    (hκ : ∀ a i, κ a i ∈ unitaryCompact (placeField i) (r + t + 2))
    (hexp : ∀ κ' : ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i),
      (∀ i, κ' i ∈ unitaryCompact (placeField i) (r + t + 2)) → ∀ x,
        φ (x * jointInclusion (r + t + 2) κ') =
          ∑ a, c a κ' * φ (x * jointInclusion (r + t + 2) (κ a)))
    {q : Full F (blockShape r t)} {k' : AdelicGL F (r + t + 2)}
    (hk'K : k' ∈ PrimitiveAdelicHeight.standardCompact F (r + t + 2))
    (hq : AdelicGL.infinite F (r + t + 2) q.val = 1)
    (hk' : AdelicGL.infinite F (r + t + 2) k' = 1)
    (hqS : ∀ v ∈ S, comp F (r + t + 2) v q.val = 1) (e : FiniteLevi F (blockShape r t))
    (hlevi : (blockShape r t).leviProjection (Adeles F) q =
      AdelicBlockParabolic.leviPair F (blockShape r t) 1 e)
    (y : ∀ v : S, FiniteLocalGL F (r + 1 + (t + 1)) v.1)
    (p : ∀ i : Index F, (blockShape r t).parabolic (placeField i))
    (k : ∀ i : Index F, unitaryCompact (placeField i) (r + t + 2)) :
    twisted (r := r) (t := t) φ s (blockSemilocal r t S y *
        jointInclusion (r + t + 2)
          (fun i => (p i : Langlands.GeneralLinear (r + t + 2) (placeField i)) * k i) *
        (q.val * k')) =
      (∏ i, inducingCharacter (blockShape r t) (placeParameter r t s)
        ((blockShape r t).leviProjection (placeField i) (p i))) *
        ∑ a, c a (fun i => k i) * cuspidalJointRealization e₀ e₁ (pairDecomposition e₀ e₁
          (sliceTensorLift A₀ A₁
            (levFactor s (AdelicBlockParabolic.leviPair F (blockShape r t) 1 e) •
              sliceTranslate A₀.subspace A₁.subspace e
                (semilocalSlice S hφ hspan s ⟨k' * jointInclusion (r + t + 2) (κ a),
                  mul_mem hk'K (jointInclusion_mem_standardCompact _ (hκ a))⟩ y))))
          (fun i => (blockShape r t).leviProjection (placeField i) (p i)) := by
  let P : ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i) := fun i => p i
  let K : ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i) := fun i => k i
  have hK : ∀ i, K i ∈ unitaryCompact (placeField i) (r + t + 2) := fun i => (k i).2
  have harr : blockSemilocal r t S y * jointInclusion (r + t + 2) (P * K) * (q.val * k') =
      jointInclusion (r + t + 2) P * (q.val * (blockSemilocal r t S y * k')) *
        jointInclusion (r + t + 2) K :=
    (semilocal_jointInclusion_arrange S y P K hq hk' hqS).trans (by simp only [mul_assoc])
  have hterm : ∀ a, twisted (r := r) (t := t) φ s (jointInclusion (r + t + 2) P *
      (q.val * (blockSemilocal r t S y * k')) * jointInclusion (r + t + 2) (κ a)) =
      (∏ i, inducingCharacter (blockShape r t) (placeParameter r t s)
        ((blockShape r t).leviProjection (placeField i) (p i))) *
        cuspidalJointRealization e₀ e₁ (pairDecomposition e₀ e₁
          (sliceTensorLift A₀ A₁
            (levFactor s (AdelicBlockParabolic.leviPair F (blockShape r t) 1 e) •
              sliceTranslate A₀.subspace A₁.subspace e
                (semilocalSlice S hφ hspan s ⟨k' * jointInclusion (r + t + 2) (κ a),
                  mul_mem hk'K (jointInclusion_mem_standardCompact _ (hκ a))⟩ y))))
          (fun i => (blockShape r t).leviProjection (placeField i) (p i)) := fun a => by
    have hz := representsSlice_parabolic hφ (semilocalSlice_spec S hφ hspan s
      ⟨k' * jointInclusion (r + t + 2) (κ a),
        mul_mem hk'K (jointInclusion_mem_standardCompact _ (hκ a))⟩ y) q e hlevi
    have hpt : jointInclusion (r + t + 2) P * (q.val * (blockSemilocal r t S y * k')) *
        jointInclusion (r + t + 2) (κ a) = jointInclusion (r + t + 2) P *
          (q.val * (blockSemilocal r t S y * (k' * jointInclusion (r + t + 2) (κ a)))) := by
      simp only [mul_assoc]
    exact (congrArg (twisted (r := r) (t := t) φ s) hpt).trans
      ((twisted_jointInclusion_parabolic hφ hz p).trans
        (congrArg (_ * ·) (finiteSliceEvaluation_jointLeviInclusion e₀ e₁ A₀ A₁ _ _)))
  refine ((congrArg (twisted (r := r) (t := t) φ s) harr).trans
    (twisted_jointUnitary_expansion hκ hexp s hK _)).trans ?_
  exact (Finset.sum_congr rfl fun a _ =>
    (congrArg (c a K * ·) (hterm a)).trans (mul_left_comm _ _ _)).trans
      (Finset.mul_sum _ _ _).symm

omit [CompactSpace (AdeleQuotient F)] in
/-- Cancelling a nonzero scalar `τ` from every term of a weighted sum:
`τ⁻¹ (P Σ_a c_a (τ X_a)) = P Σ_a c_a X_a`. -/
theorem inv_mul_mul_sum_mul {α : Type*} (s : Finset α) {τ : ℂ} (hτ : τ ≠ 0) (P : ℂ)
    (c X : α → ℂ) : τ⁻¹ * (P * ∑ a ∈ s, c a * (τ * X a)) = P * ∑ a ∈ s, c a * X a := by
  have h : ∑ a ∈ s, c a * (τ * X a) = τ * ∑ a ∈ s, c a * X a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h]
  field_simp

open private exists_semilocal_sections separatedSlice
  from Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalSection

/-- **Joint local sections of a cuspidal-pair section.** For the base point `h`, there are
`d`, Shahidi source sections `f_fin j v` at the places `v ∈ S`, linear maps
`Λ_j : ⨂_{v ∈ S} (π_v ⊗ π'_v) → A_T ⊗ A_{T'^∨}` into the finite parts of the two cusp forms
and `K`-finite induced vectors `f_inf j i` at the infinite places such that, for all local
matrices `y = (y_v)_{v ∈ S}` and all archimedean `g = (g_i)_i`,
`twisted φ s (ι_S(y) ι_∞(g) h) = (∏_{v ∈ S} determinantTwist v s (y_v)) ·
Σ_j T_Θ(Λ_j(⊗_v shahidiSourceEval (f_fin j v) (y_v)) ⊗ (⊗_i f_inf j i))(g)`,
where `T_Θ` is the joint transport of the cusp-form joint realization
`Θ = cuspidalJointRealization e₀ e₁` at the parameters `placeParameter r t s`. -/
def JointLocalSectionsStatement (D : CuspidalSpectralPresentation.{u, w} T)
    (Dd : CuspidalSpectralPresentation.{u, w} (dualRealization T')) (S : Finset (FinitePlace F))
    (φ : AdelicGL F (r + t + 2) → ℂ) (s : ℂ) (h : AdelicGL F (r + t + 2)) : Prop :=
  ∃ (d : ℕ) (f_fin : Fin d → ∀ v : S, PadicSourceSpace D Dd v.1 s)
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t s)),
    ∀ (y : ∀ v : S, FiniteLocalGL F (r + 1 + (t + 1)) v.1)
      (g : ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i)),
      twisted (r := r) (t := t) φ s (blockSemilocal r t S y * jointInclusion (r + t + 2) g * h) =
        (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)) *
          ∑ j, jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁)
            (Λ j (PiTensorProduct.tprod ℂ fun v =>
              (CompletionPadic.padicField v.1).canonicalTopologicalData.shahidiSourceEval
                (Nat.succ_pos r) (Nat.succ_pos t) s (SmoothRep.representation (D.localFactor v.1))
                (SmoothRep.representation (Dd.localFactor v.1)) (f_fin j v) (y v)) ⊗ₜ
              PiTensorProduct.tprod ℂ (f_inf j)) g

set_option maxHeartbeats 4000000 in
/-- **Joint local sections (R1).** Under the block-model hypotheses at the infinite places and
`HasFiniteSliceSpan`, every base point `h` that is trivial at the places of `S` and at all
infinite places satisfies `JointLocalSectionsStatement`. -/
theorem jointLocalSections (D : CuspidalSpectralPresentation.{u, w} T)
    (Dd : CuspidalSpectralPresentation.{u, w} (dualRealization T')) (S : Finset (FinitePlace F))
    (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ)
    (he₀ : ∀ i, IsBlockModel T.placeDensityModels i (π i (0 : Fin 2)) (e₀ i))
    (he₁ : ∀ i, IsBlockModel (dualRealization T').placeDensityModels i (π i (1 : Fin 2)) (e₁ i))
    (s : ℂ) {h : AdelicGL F (r + t + 2)} (hhS : ∀ v ∈ S, comp F (r + t + 2) v h = 1)
    (hhinf : AdelicGL.infinite F (r + t + 2) h = 1) :
    JointLocalSectionsStatement e₀ e₁ D Dd S φ s h := by
  classical
  obtain ⟨p₀, k₀, -, hk₀S, hpk⟩ := exists_parabolic_compact_away_finset S h hhS
  obtain ⟨q, k', hk'K, hqk, hqinf, hk'inf, hk'fin, hlevi₀⟩ :=
    exists_parabolic_factor_finite p₀ k₀.2 ((congrArg _ hpk).trans hhinf)
  obtain ⟨e, hlevi⟩ : ∃ e : FiniteLevi F (blockShape r t),
      (blockShape r t).leviProjection (Adeles F) q =
        AdelicBlockParabolic.leviPair F (blockShape r t) 1 e := ⟨_, hlevi₀⟩
  have hk'S : ∀ v ∈ S, comp F (r + t + 2) v k' = 1 := fun v hv =>
    (congrArg (FiniteAdelicGL.localProjection F (r + t + 2) v) hk'fin).trans (hk₀S v hv)
  have hqS : ∀ v ∈ S, comp F (r + t + 2) v q.val = 1 := fun v hv => by
    have h1 : comp F (r + t + 2) v (q.val * k') = 1 :=
      (congrArg _ (hqk.trans hpk)).trans (hhS v hv)
    rwa [map_mul, hk'S v hv, mul_one] at h1
  obtain ⟨n, κ, c, hκ, hexp, hsmooth, hfin⟩ := exists_jointUnitary_expansion hφ
  have hkaK : ∀ a, k' * jointInclusion (r + t + 2) (κ a) ∈
      PrimitiveAdelicHeight.standardCompact F (r + t + 2) :=
    fun a => mul_mem hk'K (jointInclusion_mem_standardCompact _ (hκ a))
  have hkaS : ∀ a, ∀ v ∈ S, comp F (r + t + 2) v (k' * jointInclusion (r + t + 2) (κ a)) = 1 :=
    fun a v hv => by
      rw [map_mul, hk'S v hv, one_mul]
      exact (congrArg (FiniteAdelicGL.localProjection F (r + t + 2) v)
        (finite_jointInclusion _ (κ a))).trans (map_one _)
  choose m fs qq hsec using fun a =>
    exists_semilocal_sections D Dd S hφ hspan s ⟨_, hkaK a⟩ (hkaS a)
  obtain ⟨V, hVfin, hVst, hV⟩ :=
    exists_compactSlice_support (π := π) e₀ e₁ hφ D.finiteSlice Dd.finiteSlice s
  have : ∀ i, FiniteDimensional ℂ (V i) := hVfin
  let M := ⨂[ℂ] v : S, PairSpace D Dd v.1
  let U : (∀ v : S, FiniteLocalGL F (r + 1 + (t + 1)) v.1) → (Σ a : Fin n, Fin (m a)) → M :=
    fun y b => PiTensorProduct.tprod ℂ fun v =>
      (CompletionPadic.padicField v.1).canonicalTopologicalData.shahidiSourceEval
        (Nat.succ_pos r) (Nat.succ_pos t) s (SmoothRep.representation (D.localFactor v.1))
        (SmoothRep.representation (Dd.localFactor v.1)) (fs b.1 b.2 v) (y v)
  let sep := separationEquiv D Dd S
  let Zmap : Fin n → ((Σ a : Fin n, Fin (m a)) → M) →ₗ[ℂ]
      ⨂[ℂ] i, pairCarrier D.finiteSlice.subspace.Space Dd.finiteSlice.subspace.Space i :=
    fun a => ∑ l : Fin (m a), sep.toLinearMap ∘ₗ (TensorProduct.mk ℂ M _).flip (qq a l) ∘ₗ
      LinearMap.proj (⟨a, l⟩ : Σ a : Fin n, Fin (m a))
  let ce := levFactor s (AdelicBlockParabolic.leviPair F (blockShape r t) 1 e)
  let Γ : (⨂[ℂ] i, pairCarrier D.finiteSlice.subspace.Space Dd.finiteSlice.subspace.Space i) →ₗ[ℂ]
      JointCoefficients (PairFinite T (dualRealization T')) π :=
    (pairDecomposition e₀ e₁).toLinearMap ∘ₗ sliceTensorLift D.finiteSlice Dd.finiteSlice ∘ₗ
      (ce • sliceTranslate D.finiteSlice.subspace Dd.finiteSlice.subspace e)
  let L : Fin n → ((Σ a : Fin n, Fin (m a)) → M) →ₗ[ℂ]
      JointCoefficients (PairFinite T (dualRealization T')) π := fun a => Γ ∘ₗ Zmap a
  have hZ : ∀ a y, Zmap a (U y) = (semilocalTwist (r := r) (t := t) S s y)⁻¹ •
      semilocalSlice S hφ hspan s ⟨_, hkaK a⟩ y := fun a y => by
    have h1 : sep (separatedSlice D Dd S hφ hspan s ⟨_, hkaK a⟩ y) =
        (semilocalTwist (r := r) (t := t) S s y)⁻¹ • semilocalSlice S hφ hspan s ⟨_, hkaK a⟩ y :=
      sep.apply_symm_apply _
    refine Eq.trans ?_ h1
    refine (LinearMap.sum_apply _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg sep (hsec a y)).symm
    exact (map_sum sep _ _).symm
  have hsl : ∀ a y, semilocalSlice S hφ hspan s ⟨_, hkaK a⟩ y =
      semilocalTwist (r := r) (t := t) S s y • Zmap a (U y) := fun a y => by
    refine Eq.trans ?_ (congrArg (semilocalTwist (r := r) (t := t) S s y • ·) (hZ a y)).symm
    exact (((smul_smul _ _ _).trans (congrArg (· • _)
      (mul_inv_cancel₀ (semilocalTwist_ne_zero (r := r) (t := t) S s y)))).trans
        (one_smul _ _)).symm
  have hmem : ∀ a y, L a (U y) ∈ LinearMap.range (LinearMap.lTensor
      (PairFinite T (dualRealization T')) (PiTensorProduct.map fun i => (V i).subtype)) :=
    fun a y => by
      have hz : RepresentsSlice D.finiteSlice.subspace Dd.finiteSlice.subspace φ s
          (blockSemilocal r t S y * k' * jointInclusion (r + t + 2) (κ a))
          (semilocalSlice S hφ hspan s ⟨_, hkaK a⟩ y) :=
        (semilocalSlice_spec S hφ hspan s ⟨_, hkaK a⟩ y).congr_point (mul_assoc _ _ _).symm
      have hx : AdelicGL.infinite F (r + t + 2) (blockSemilocal r t S y * k') = 1 := by
        rw [map_mul, hk'inf, mul_one]
        exact infinite_semilocalAt _ _ _
      have h0 := pairDecomposition_translate_mem e₀ e₁ hV hφ hspan hx (κ a) (hκ a) hz
        (e (0 : Fin 2)) (e (1 : Fin 2))
      have hL : L a (U y) = (semilocalTwist (r := r) (t := t) S s y)⁻¹ • (ce •
          pairDecomposition e₀ e₁ (TensorProduct.map
            (T.realization.finiteRepresentation (e (0 : Fin 2)))
            ((dualRealization T').realization.finiteRepresentation (e (1 : Fin 2)))
            (sliceTensorLift D.finiteSlice Dd.finiteSlice
              (semilocalSlice S hφ hspan s ⟨_, hkaK a⟩ y)))) :=
        (congrArg Γ (hZ a y)).trans ((map_smul Γ _ _).trans (congrArg (_ • ·)
          (pairDecomposition_sliceTranslate e₀ e₁ _ _ ce e _)))
      exact LinearMap.mem_range.mpr ((LinearMap.mem_range.mp
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ ce h0))).imp fun w hw => hw.trans hL.symm)
  let G : (∀ v : S, FiniteLocalGL F (r + 1 + (t + 1)) v.1) →
      (∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i)) → ℂ := fun y g =>
    (semilocalTwist (r := r) (t := t) S s y)⁻¹ *
      twisted (r := r) (t := t) φ s (blockSemilocal r t S y * jointInclusion (r + t + 2) g * h)
  have hG : ∀ y (p : ∀ i : Index F, (blockShape r t).parabolic (placeField i))
      (k : ∀ i : Index F, unitaryCompact (placeField i) (r + t + 2)),
      G y (fun i => (p i : Langlands.GeneralLinear (r + t + 2) (placeField i)) * k i) =
        (∏ i, inducingCharacter (blockShape r t) (placeParameter r t s)
          ((blockShape r t).leviProjection (placeField i) (p i))) *
          ∑ a, c a (fun i => k i) * cuspidalJointRealization e₀ e₁ (L a (U y))
            (fun i => (blockShape r t).leviProjection (placeField i) (p i)) := fun y p k => by
    have hcore := twisted_semilocal_jointInclusion e₀ e₁ hφ hspan S s hκ hexp hk'K hqinf hk'inf
      hqS e hlevi y p k
    have hΓ' : ∀ a, pairDecomposition e₀ e₁ (sliceTensorLift D.finiteSlice Dd.finiteSlice
        (levFactor s (AdelicBlockParabolic.leviPair F (blockShape r t) 1 e) •
          sliceTranslate D.finiteSlice.subspace Dd.finiteSlice.subspace e
            (semilocalSlice S hφ hspan s ⟨_, hkaK a⟩ y))) =
        semilocalTwist (r := r) (t := t) S s y • L a (U y) := fun a =>
      (congrArg Γ (hsl a y)).trans (map_smul Γ _ _)
    have hΓ : ∀ a, cuspidalJointRealization e₀ e₁ (pairDecomposition e₀ e₁
        (sliceTensorLift D.finiteSlice Dd.finiteSlice
          (levFactor s (AdelicBlockParabolic.leviPair F (blockShape r t) 1 e) •
            sliceTranslate D.finiteSlice.subspace Dd.finiteSlice.subspace e
              (semilocalSlice S hφ hspan s ⟨_, hkaK a⟩ y))))
        (fun i => (blockShape r t).leviProjection (placeField i) (p i)) =
        semilocalTwist (r := r) (t := t) S s y * cuspidalJointRealization e₀ e₁ (L a (U y))
          (fun i => (blockShape r t).leviProjection (placeField i) (p i)) := fun a =>
      (congrArg (fun w => cuspidalJointRealization e₀ e₁ w
          (fun i => (blockShape r t).leviProjection (placeField i) (p i))) (hΓ' a)).trans
        (congrArg (fun f => f (fun i => (blockShape r t).leviProjection (placeField i) (p i)))
          (map_smul (cuspidalJointRealization e₀ e₁) _ _))
    refine (congrArg (fun x => (semilocalTwist (r := r) (t := t) S s y)⁻¹ *
      twisted (r := r) (t := t) φ s (blockSemilocal r t S y * jointInclusion (r + t + 2)
        (fun i => (p i : Langlands.GeneralLinear (r + t + 2) (placeField i)) * k i) * x))
      (hqk.trans hpk).symm).trans ?_
    refine (congrArg (_ * ·) hcore).trans ?_
    refine Eq.trans ?_ (inv_mul_mul_sum_mul Finset.univ
      (semilocalTwist_ne_zero (r := r) (t := t) S s y) _ _ _)
    exact congrArg (fun z => (semilocalTwist (r := r) (t := t) S s y)⁻¹ *
      ((∏ i, inducingCharacter (blockShape r t) (placeParameter r t s)
        ((blockShape r t).leviProjection (placeField i) (p i))) * z))
      (Finset.sum_congr rfl fun a _ => congrArg (c a (fun i => k i) * ·) (hΓ a))
  obtain ⟨d, Λ₁, f, hf⟩ := exists_jointTransport_expansion_of_family
    (isJointRealization_cuspidalJoint e₀ e₁ he₀ he₁) (placeCompactFactor (r + t + 2))
    (fun _ => placeParameter r t s) V hVst c hsmooth hfin L U hmem G hG
  obtain ⟨d', bi, Λ, f', hf'⟩ := exists_jointTransport_entries (fun _ => placeParameter r t s)
    (cuspidalJointRealization e₀ e₁) Λ₁ f
  unfold JointLocalSectionsStatement
  refine ⟨d', fun j => fs (bi j).1 (bi j).2, Λ, f', fun y g => ?_⟩
  exact (mul_inv_cancel_left₀ (semilocalTwist_ne_zero (r := r) (t := t) S s y) _).symm.trans
    (congrArg (semilocalTwist (r := r) (t := t) S s y * ·) ((hf y g).trans (hf' (U y) g)))

end Slices

end Langlands.Global.CuspidalPairEisenstein
