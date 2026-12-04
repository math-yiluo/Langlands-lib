import Langlands.Representation.Archimedean.HarishChandraPair
import Langlands.Analysis.FrechetFiniteCodimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Closed coboundaries for Fréchet coefficient modules

Let `(𝔤, K)` be Harish-Chandra pair data with `𝔤` finite-dimensional over `ℂ`, and let `V` be a
complete metrizable locally convex space on which every `ρ(k)` and every `π(X)` acts
continuously. Give the alternating maps of degree `q` the topology of pointwise convergence
(`PointwiseCochain`); by multilinear expansion along a basis of `𝔤` it is the topology of
convergence at the finitely many basis tuples, so they form Fréchet spaces in which the
cochains and the cocycles are closed, and so is the set `differentialGraph` of pairs `(h, z)`
of a cochain `h` of degree `q` and a cocycle `z` of degree `q + 1` with `d h = z` (the graph of
the Chevalley–Eilenberg differential restricted to `C^q × Z^{q+1}`; the differential of a
cochain need not be a cocycle under these hypotheses). When `H^{q+1}(𝔤, K; V)` is
finite-dimensional, the coboundaries of degree `q + 1`, the cocycles admitting a relative
primitive, are closed in the cocycles (`Langlands.Analysis.isClosed_range_of_finite_cokernel`,
applied to the projection of `differentialGraph` onto the cocycles, whose range they are).
Hence a cocycle that is a pointwise limit of coboundaries is a coboundary
(`HarishChandraPair.exists_cochain_of_tendsto`): this is the argument of Borel–Wallach,
*Continuous cohomology, discrete subgroups, and representations of reductive groups*, 2nd ed.,
proof of Lemma VII.3.3.

For a finite-dimensional `W`, `CoefficientTensor V W` is `V ⊗ W` with the topology of the
coordinates along a basis of `W`; `TensorProduct.map A B` is continuous for continuous `A`. -/

noncomputable section

open Filter Topology Set
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV uW

/-! ## Cochains with the topology of pointwise convergence -/

/-- The alternating `k`-linear maps `𝔤^k → V`, to be given the topology of pointwise
convergence. -/
def PointwiseCochain (L : Type uL) [LieRing L] [LieAlgebra ℂ L] (V : Type uV) [AddCommGroup V]
    [Module ℂ V] (k : ℕ) : Type (max uL uV) :=
  L [⋀^Fin k]→ₗ[ℂ] V

namespace PointwiseCochain

variable {L : Type uL} [LieRing L] [LieAlgebra ℂ L] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (k : ℕ)

instance : AddCommGroup (PointwiseCochain L V k) :=
  inferInstanceAs (AddCommGroup (L [⋀^Fin k]→ₗ[ℂ] V))

instance : Module ℂ (PointwiseCochain L V k) :=
  inferInstanceAs (Module ℂ (L [⋀^Fin k]→ₗ[ℂ] V))

/-- The identification of the alternating maps with `PointwiseCochain`. -/
def equiv : (L [⋀^Fin k]→ₗ[ℂ] V) ≃ₗ[ℂ] PointwiseCochain L V k :=
  LinearEquiv.refl ℂ _

/-- The values of a cochain, as a linear map to all functions `𝔤^k → V`. -/
def values : PointwiseCochain L V k →ₗ[ℂ] ((Fin k → L) → V) where
  toFun f := ⇑((equiv k).symm f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem values_equiv (f : L [⋀^Fin k]→ₗ[ℂ] V) : values k (equiv k f) = ⇑f :=
  rfl

theorem values_apply (f : PointwiseCochain L V k) (x : Fin k → L) :
    values k f x = (equiv k).symm f x :=
  rfl

theorem values_injective : Function.Injective (values (L := L) (V := V) k) :=
  fun _ _ h => (equiv k).symm.injective (AlternatingMap.coe_injective h)

/-- Multilinear expansion of an alternating map along a basis. -/
theorem apply_eq_sum_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ L)
    (f : L [⋀^Fin k]→ₗ[ℂ] V) (x : Fin k → L) :
    f x = ∑ r : Fin k → ι, (∏ j, b.repr (x j) (r j)) • f (fun j => b (r j)) := by
  have hx : x = fun j => ∑ a, b.repr (x j) a • b a :=
    funext fun j => (b.sum_repr (x j)).symm
  conv_lhs => rw [hx]
  rw [← f.coe_multilinearMap, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MultilinearMap.map_smul_univ]

/-- The functions `𝔤^k → V` that are multilinear and alternating. -/
def alternatingFunctions : Set ((Fin k → L) → V) :=
  {g | (∀ (x : Fin k → L) (i : Fin k) (a c : L),
      g (Function.update x i (a + c)) = g (Function.update x i a) + g (Function.update x i c)) ∧
    (∀ (x : Fin k → L) (i : Fin k) (t : ℂ) (a : L),
      g (Function.update x i (t • a)) = t • g (Function.update x i a)) ∧
    ∀ (x : Fin k → L) (i j : Fin k), x i = x j → i ≠ j → g x = 0}

theorem range_values : range (values (L := L) (V := V) k) = alternatingFunctions k := by
  ext g
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun x i a c => ?_, fun x i t a => ?_, fun x i j hx hij => ?_⟩
    · exact ((equiv k).symm f).map_update_add x i a c
    · exact ((equiv k).symm f).map_update_smul x i t a
    · exact ((equiv k).symm f).map_eq_zero_of_eq x hx hij
  · rintro ⟨hadd, hsmul, halt⟩
    let f : L [⋀^Fin k]→ₗ[ℂ] V :=
      { toFun := g
        map_update_add' := fun x i a c => by convert hadd x i a c
        map_update_smul' := fun x i t a => by convert hsmul x i t a
        map_eq_zero_of_eq' := fun x i j hx hij => halt x i j hx hij }
    exact ⟨equiv k f, rfl⟩

variable [UniformSpace V] [IsUniformAddGroup V]

instance instUniformSpace : UniformSpace (PointwiseCochain L V k) :=
  UniformSpace.comap (values k) inferInstance

omit [IsUniformAddGroup V] in
theorem isUniformInducing_values : IsUniformInducing (values (L := L) (V := V) k) :=
  isUniformInducing_iff_uniformSpace.mpr rfl

omit [IsUniformAddGroup V] in
theorem isInducing_values : IsInducing (values (L := L) (V := V) k) :=
  (isUniformInducing_values k).isInducing

omit [IsUniformAddGroup V] in
theorem isEmbedding_values : IsEmbedding (values (L := L) (V := V) k) :=
  ⟨isInducing_values k, values_injective k⟩

instance : IsUniformAddGroup (PointwiseCochain L V k) :=
  IsUniformAddGroup.comap (values k)

omit [IsUniformAddGroup V] in
theorem continuous_values_apply (x : Fin k → L) :
    Continuous fun f : PointwiseCochain L V k => values k f x :=
  (continuous_apply x).comp (isInducing_values k).continuous

instance [T2Space V] : T2Space (PointwiseCochain L V k) :=
  (isEmbedding_values k).t2Space

instance [ContinuousSMul ℂ V] : ContinuousSMul ℂ (PointwiseCochain L V k) :=
  continuousSMul_induced (values k)

instance [LocallyConvexSpace ℝ V] : LocallyConvexSpace ℝ (PointwiseCochain L V k) :=
  LocallyConvexSpace.induced ((values k).restrictScalars ℝ)

theorem isClosed_alternatingFunctions [T2Space V] [ContinuousConstSMul ℂ V] :
    IsClosed (alternatingFunctions (L := L) (V := V) k) := by
  have h1 : IsClosed {g : (Fin k → L) → V | ∀ (x : Fin k → L) (i : Fin k) (a c : L),
      g (Function.update x i (a + c)) =
        g (Function.update x i a) + g (Function.update x i c)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun i => isClosed_iInter fun a =>
      isClosed_iInter fun c => isClosed_eq (continuous_apply _)
        ((continuous_apply (Function.update x i a)).fun_add
          (continuous_apply (Function.update x i c)))
  have h2 : IsClosed {g : (Fin k → L) → V | ∀ (x : Fin k → L) (i : Fin k) (t : ℂ) (a : L),
      g (Function.update x i (t • a)) = t • g (Function.update x i a)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun i => isClosed_iInter fun t =>
      isClosed_iInter fun a => isClosed_eq (continuous_apply _)
        ((continuous_apply _).fun_const_smul t)
  have h3 : IsClosed {g : (Fin k → L) → V |
      ∀ (x : Fin k → L) (i j : Fin k), x i = x j → i ≠ j → g x = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply _) continuous_const
  exact h1.inter (h2.inter h3)

instance [CompleteSpace V] [T2Space V] [ContinuousConstSMul ℂ V] :
    CompleteSpace (PointwiseCochain L V k) := by
  rw [completeSpace_iff_isComplete_range (isUniformInducing_values k), range_values]
  exact (isClosed_alternatingFunctions k).isComplete

/-- The values at the basis tuples determine a cochain continuously. -/
theorem isInducing_basisValues [Module.Finite ℂ L] [ContinuousConstSMul ℂ V] :
    IsInducing (fun (f : PointwiseCochain L V k) (r : Fin k → Fin (Module.finrank ℂ L)) =>
      values k f (fun j => Module.finBasis ℂ L (r j))) := by
  set b := Module.finBasis ℂ L
  let ext : ((Fin k → Fin (Module.finrank ℂ L)) → V) → ((Fin k → L) → V) :=
    fun u x => ∑ r : Fin k → Fin (Module.finrank ℂ L), (∏ j, b.repr (x j) (r j)) • u r
  have hext : Continuous ext :=
    continuous_pi fun x => continuous_finsetSum _ fun r _ => (continuous_apply r).const_smul _
  refine IsInducing.of_comp (continuous_pi fun r => continuous_values_apply k _) hext ?_
  have hcomp : (ext ∘ fun (f : PointwiseCochain L V k) (r : Fin k → Fin (Module.finrank ℂ L)) =>
      values k f (fun j => b (r j))) = values k := by
    funext f x
    exact (apply_eq_sum_basis k b ((equiv k).symm f) x).symm
  rw [hcomp]
  exact isInducing_values k

instance [Module.Finite ℂ L] [ContinuousConstSMul ℂ V] [FirstCountableTopology V] :
    FirstCountableTopology (PointwiseCochain L V k) :=
  (isInducing_basisValues k).firstCountableTopology

end PointwiseCochain

/-! ## Closed cochains, cocycles and the restricted graph of the differential -/

section Closed

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V] [T2Space V]
  (P : HarishChandraPair K L) (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)

open PointwiseCochain

/-- The cochains of degree `q`, as a subspace of `PointwiseCochain`. -/
def pointwiseCochains (q : ℕ) : Submodule ℂ (PointwiseCochain L V q) :=
  (P.cochains ρ π q).comap (equiv q).symm.toLinearMap

/-- The cocycles of degree `q`, as a subspace of `PointwiseCochain`. -/
def pointwiseCocycles (q : ℕ) : Submodule ℂ (PointwiseCochain L V q) :=
  (P.cocycles ρ π q).comap (equiv q).symm.toLinearMap

/-- The restriction of the graph of the Chevalley–Eilenberg differential to `C^q × Z^{q+1}`:
the pairs `(h, z)` of a cochain `h` of degree `q` and a cocycle `z` of degree `q + 1` with
`d h = z`. The hypotheses do not require the differential to map cochains to cocycles, so this is
in general not the graph of a map `C^q → Z^{q+1}`; its projection to the second coordinate is the
space `P.coboundaries ρ π (q + 1)` of cocycles admitting a relative primitive. -/
def differentialGraph (q : ℕ) :
    Submodule ℂ (PointwiseCochain L V q × PointwiseCochain L V (q + 1)) where
  carrier := {p | p.1 ∈ pointwiseCochains P ρ π q ∧ p.2 ∈ pointwiseCocycles P ρ π (q + 1) ∧
    chevalleyEilenbergDifferential π q ((equiv q).symm p.1) = values (q + 1) p.2}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _, by
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero]⟩
  add_mem' {a b} ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2.1 hb.2.1, by
    simp only [Prod.fst_add, Prod.snd_add, map_add, ha.2.2, hb.2.2]⟩
  smul_mem' c a ha := ⟨Submodule.smul_mem _ c ha.1, Submodule.smul_mem _ c ha.2.1, by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ha.2.2]⟩

variable {P ρ π}

omit [T2Space V] in
theorem continuous_differential_apply (hπ : ∀ X, Continuous (π X)) (q : ℕ)
    (x : Fin (q + 1) → L) :
    Continuous fun f : PointwiseCochain L V q =>
      chevalleyEilenbergDifferential π q ((equiv q).symm f) x := by
  simp only [chevalleyEilenbergDifferential_apply]
  refine (continuous_finsetSum _ fun j _ => ?_).add
    (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ?_)
  · refine Continuous.fun_const_smul ?_ _
    exact (hπ (x j)).comp (continuous_values_apply (L := L) (V := V) q (Fin.removeNth j x))
  · refine Continuous.fun_const_smul ?_ _
    exact continuous_values_apply (L := L) (V := V) q _

theorem isClosed_pointwiseCochains (hρ : ∀ k, Continuous (ρ k)) (hπ : ∀ X, Continuous (π X))
    (q : ℕ) : IsClosed (pointwiseCochains P ρ π q : Set (PointwiseCochain L V q)) := by
  have hset : (pointwiseCochains P ρ π q : Set (PointwiseCochain L V q)) =
      ({f | ∀ (x : Fin q → L) (i : Fin q), x i ∈ P.kAlgebra → values q f x = 0} ∩
        {f | ∀ y ∈ P.kAlgebra, ∀ x : Fin q → L,
          π y (values q f x) = ∑ i : Fin q, values q f (Function.update x i ⁅y, x i⁆)}) ∩
      {f | ∀ (k : K) (x : Fin q → L), values q f (fun i => P.ad k (x i)) = ρ k (values q f x)} :=
    rfl
  rw [hset]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_values_apply q _) continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun x =>
      isClosed_eq ((hπ y).comp (continuous_values_apply q _))
        (continuous_finsetSum _ fun i _ => continuous_values_apply q _)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun x =>
      isClosed_eq (continuous_values_apply q _) ((hρ k).comp (continuous_values_apply q _))

theorem isClosed_pointwiseCocycles (hρ : ∀ k, Continuous (ρ k)) (hπ : ∀ X, Continuous (π X))
    (q : ℕ) :
    IsClosed (pointwiseCocycles P ρ π (q + 1) : Set (PointwiseCochain L V (q + 1))) := by
  have hset : (pointwiseCocycles P ρ π (q + 1) : Set (PointwiseCochain L V (q + 1))) =
      (pointwiseCochains P ρ π (q + 1) : Set (PointwiseCochain L V (q + 1))) ∩
        {f | ∀ x, chevalleyEilenbergDifferential π (q + 1) ((equiv (q + 1)).symm f) x = 0} := by
    ext f
    change _ ∧ _ ↔ _ ∧ _
    refine and_congr Iff.rfl ?_
    change chevalleyEilenbergDifferential π (q + 1) ((equiv (q + 1)).symm f) = 0 ↔ _
    constructor
    · intro h x
      rw [h]
      rfl
    · intro h
      ext x
      exact h x
  rw [hset]
  refine (isClosed_pointwiseCochains hρ hπ (q + 1)).inter ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_differential_apply hπ (q + 1) x) continuous_const

theorem isClosed_differentialGraph (hρ : ∀ k, Continuous (ρ k)) (hπ : ∀ X, Continuous (π X))
    (q : ℕ) :
    IsClosed (differentialGraph P ρ π q :
      Set (PointwiseCochain L V q × PointwiseCochain L V (q + 1))) := by
  have hset : (differentialGraph P ρ π q :
      Set (PointwiseCochain L V q × PointwiseCochain L V (q + 1))) =
      (Prod.fst ⁻¹' (pointwiseCochains P ρ π q : Set (PointwiseCochain L V q))) ∩
        ((Prod.snd ⁻¹' (pointwiseCocycles P ρ π (q + 1) : Set (PointwiseCochain L V (q + 1)))) ∩
          {p | ∀ x, chevalleyEilenbergDifferential π q ((equiv q).symm p.1) x =
            values (q + 1) p.2 x}) := by
    ext p
    change _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _
    rw [funext_iff]
    exact Iff.rfl
  rw [hset]
  refine ((isClosed_pointwiseCochains hρ hπ q).preimage continuous_fst).inter
    (((isClosed_pointwiseCocycles hρ hπ q).preimage continuous_snd).inter ?_)
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun x =>
    isClosed_eq ((continuous_differential_apply hπ q x).comp continuous_fst)
      ((continuous_values_apply (q + 1) x).comp continuous_snd)

end Closed

/-! ## Limits of coboundaries -/

section Limit

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [ContinuousSMul ℂ V] [LocallyConvexSpace ℝ V] [FirstCountableTopology V] [CompleteSpace V]
  [T2Space V]

open PointwiseCochain

/-- **Borel–Wallach, proof of Lemma VII.3.3.** Let `V` be a Fréchet space (complete, metrizable,
locally convex) on which every `ρ(k)` and `π(X)` acts continuously, `𝔤` finite-dimensional, and
`H^{q+1}(𝔤, K; V)` finite-dimensional. A cocycle `c` of degree `q + 1` that is the pointwise
limit of cocycles `s a` that are coboundaries is a coboundary. -/
theorem exists_cochain_of_tendsto (P : HarishChandraPair K L) (ρ : Representation ℂ K V)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (hρ : ∀ k, Continuous (ρ k)) (hπ : ∀ X, Continuous (π X))
    (q : ℕ) (hfin : Module.Finite ℂ (P.cohomology ρ π (q + 1)))
    {c : L [⋀^Fin (q + 1)]→ₗ[ℂ] V} (hc : c ∈ P.cocycles ρ π (q + 1))
    {α : Type*} (l : Filter α) [l.NeBot] (s : α → L [⋀^Fin (q + 1)]→ₗ[ℂ] V)
    (hsZ : ∀ a, s a ∈ P.cocycles ρ π (q + 1))
    (hsB : ∀ a, ∃ h ∈ P.cochains ρ π q, chevalleyEilenbergDifferential π q h = ⇑(s a))
    (hlim : ∀ x, Tendsto (fun a => s a x) l (𝓝 (c x))) :
    ∃ h ∈ P.cochains ρ π q, chevalleyEilenbergDifferential π q h = ⇑c := by
  have := hfin
  set E := differentialGraph P ρ π q
  set Z := pointwiseCocycles P ρ π (q + 1)
  -- the topological structure of the restricted graph `E` and of the cocycles `Z`
  let : IsUniformAddGroup E := E.toAddSubgroup.isUniformAddGroup
  let : IsUniformAddGroup Z := Z.toAddSubgroup.isUniformAddGroup
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  let : ContinuousSMul ℝ Z := IsScalarTower.continuousSMul ℂ
  let : ContinuousSMul ℝ (PointwiseCochain L V q) := IsScalarTower.continuousSMul ℂ
  let : ContinuousSMul ℝ (PointwiseCochain L V (q + 1)) := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ E := inferInstanceAs (LocallyConvexSpace ℝ (E.restrictScalars ℝ))
  let : CompleteSpace E := (isClosed_differentialGraph hρ hπ q).completeSpace_coe
  let : CompleteSpace Z := (isClosed_pointwiseCocycles hρ hπ q).completeSpace_coe
  let : FirstCountableTopology E :=
    (show IsInducing (Subtype.val : E → PointwiseCochain L V q × PointwiseCochain L V (q + 1))
      from IsInducing.subtypeVal).firstCountableTopology
  let : FirstCountableTopology Z :=
    (show IsInducing (Subtype.val : Z → PointwiseCochain L V (q + 1))
      from IsInducing.subtypeVal).firstCountableTopology
  let : (uniformity Z).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  let : BaireSpace Z := inferInstance
  -- the projection of the restricted graph onto the cocycles
  let T : E →L[ℂ] Z :=
    ⟨((LinearMap.snd ℂ _ _).comp E.subtype).codRestrict Z fun p => p.2.2.1,
      (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  have hT (p : E) : (T p).1 = p.1.2 := rfl
  -- the range of `T` is the space of coboundaries
  let e : Z ≃ₗ[ℂ] P.cocycles ρ π (q + 1) :=
    { toFun := fun z => ⟨(equiv (q + 1)).symm z.1, z.2⟩
      invFun := fun z => ⟨equiv (q + 1) z.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange : (LinearMap.range T.toLinearMap).map e.toLinearMap =
      P.coboundaries ρ π (q + 1) := by
    ext z
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨(equiv q).symm p.1.1, p.2.1, p.2.2.2⟩
    · rintro ⟨h, hh, hdz⟩
      refine ⟨⟨equiv (q + 1) z.1, z.2⟩, ⟨⟨(equiv q h, equiv (q + 1) z.1), hh, z.2, hdz⟩, rfl⟩,
        rfl⟩
  have hfinC : Module.Finite ℂ (Z ⧸ LinearMap.range T.toLinearMap) :=
    Module.Finite.equiv (Submodule.Quotient.equiv _ _ e hrange).symm
  have hfinR : Module.Finite ℝ (Z ⧸ LinearMap.range (T.restrictScalars ℝ).toLinearMap) := by
    have : Module.Finite ℝ (Z ⧸ LinearMap.range T.toLinearMap) := Module.Finite.trans ℂ _
    rw [ContinuousLinearMap.coe_restrictScalars, LinearMap.range_restrictScalars]
    exact Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv ℝ _).symm
  have hclosed : IsClosed (range T) :=
    Langlands.Analysis.isClosed_range_of_finite_cokernel (T.restrictScalars ℝ)
  -- `c` is a limit of elements of the range
  let cZ : Z := ⟨equiv (q + 1) c, hc⟩
  let sZ : α → Z := fun a => ⟨equiv (q + 1) (s a), hsZ a⟩
  have hlimZ : Tendsto sZ l (𝓝 cZ) := by
    refine tendsto_subtype_rng.mpr ?_
    refine (isInducing_values (q + 1)).tendsto_nhds_iff.mpr ?_
    exact tendsto_pi_nhds.mpr hlim
  have hmem : ∀ a, sZ a ∈ range T := by
    intro a
    obtain ⟨h, hh, hdh⟩ := hsB a
    exact ⟨⟨(equiv q h, equiv (q + 1) (s a)), hh, hsZ a, hdh⟩, rfl⟩
  obtain ⟨p, hp⟩ := hclosed.mem_of_tendsto hlimZ (Eventually.of_forall hmem)
  refine ⟨(equiv q).symm p.1.1, p.2.1, ?_⟩
  have h2 : p.1.2 = equiv (q + 1) c := by
    rw [← hT p, hp]
  rw [p.2.2.2, h2]
  rfl

end Limit

/-! ## Tensor products with a finite-dimensional space -/

/-- `V ⊗ W` for a finite-dimensional `W`, to be given the topology of the coordinates along a
basis of `W`. -/
def CoefficientTensor (V : Type uV) [AddCommGroup V] [Module ℂ V] (W : Type uW) [AddCommGroup W]
    [Module ℂ W] : Type (max uV uW) :=
  V ⊗[ℂ] W

namespace CoefficientTensor

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

instance : AddCommGroup (CoefficientTensor V W) := inferInstanceAs (AddCommGroup (V ⊗[ℂ] W))

instance : Module ℂ (CoefficientTensor V W) := inferInstanceAs (Module ℂ (V ⊗[ℂ] W))

/-- The identification of `V ⊗ W` with `CoefficientTensor V W`. -/
def equiv : (V ⊗[ℂ] W) ≃ₗ[ℂ] CoefficientTensor V W :=
  LinearEquiv.refl ℂ _

variable [Module.Finite ℂ W]

/-- The coordinates of a tensor along the basis `Module.finBasis ℂ W`. -/
def coords : CoefficientTensor V W ≃ₗ[ℂ] (Fin (Module.finrank ℂ W) → V) :=
  (equiv.symm.trans (TensorProduct.congr (LinearEquiv.refl ℂ V)
    (Module.finBasis ℂ W).equivFun)).trans
    (TensorProduct.piScalarRight ℂ ℂ V (Fin (Module.finrank ℂ W)))

theorem coords_equiv (t : V ⊗[ℂ] W) :
    coords (equiv t) = TensorProduct.piScalarRight ℂ ℂ V (Fin (Module.finrank ℂ W))
      (TensorProduct.congr (LinearEquiv.refl ℂ V) (Module.finBasis ℂ W).equivFun t) :=
  rfl

theorem coords_tmul (v : V) (w : W) (i : Fin (Module.finrank ℂ W)) :
    coords (equiv (v ⊗ₜ[ℂ] w)) i = (Module.finBasis ℂ W).repr w i • v := by
  rw [coords_equiv, TensorProduct.congr_tmul, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  rfl

theorem coords_rTensor (A : V →ₗ[ℂ] V) (t : V ⊗[ℂ] W) (i : Fin (Module.finrank ℂ W)) :
    coords (equiv (A.rTensor W t)) i = A (coords (equiv t) i) := by
  induction t using TensorProduct.inductionOn with
  | tmul v w => simp only [LinearMap.rTensor_tmul, coords_tmul, map_smul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem coords_map (A : V →ₗ[ℂ] V) (B : W →ₗ[ℂ] W) (t : V ⊗[ℂ] W)
    (i : Fin (Module.finrank ℂ W)) :
    coords (equiv (TensorProduct.map A B t)) i =
      ∑ j, (Module.finBasis ℂ W).repr (B (Module.finBasis ℂ W j)) i • A (coords (equiv t) j) := by
  set b := Module.finBasis ℂ W
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [TensorProduct.map_tmul, coords_tmul, map_smul, smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy, smul_add, Finset.sum_add_distrib]

variable [UniformSpace V] [IsUniformAddGroup V]

instance instUniformSpace : UniformSpace (CoefficientTensor V W) :=
  UniformSpace.comap (coords (V := V) (W := W)) inferInstance

omit [IsUniformAddGroup V] in
theorem isUniformInducing_coords : IsUniformInducing (coords (V := V) (W := W)) :=
  isUniformInducing_iff_uniformSpace.mpr rfl

omit [IsUniformAddGroup V] in
theorem isInducing_coords : IsInducing (coords (V := V) (W := W)) :=
  isUniformInducing_coords.isInducing

instance : IsUniformAddGroup (CoefficientTensor V W) :=
  IsUniformAddGroup.comap (coords (V := V) (W := W))

instance [T2Space V] : T2Space (CoefficientTensor V W) :=
  (IsEmbedding.mk isInducing_coords coords.injective).t2Space

instance [ContinuousSMul ℂ V] : ContinuousSMul ℂ (CoefficientTensor V W) :=
  continuousSMul_induced (coords (V := V) (W := W))

instance [LocallyConvexSpace ℝ V] : LocallyConvexSpace ℝ (CoefficientTensor V W) :=
  LocallyConvexSpace.induced ((coords (V := V) (W := W)).toLinearMap.restrictScalars ℝ)

instance [FirstCountableTopology V] : FirstCountableTopology (CoefficientTensor V W) :=
  isInducing_coords.firstCountableTopology

instance [CompleteSpace V] : CompleteSpace (CoefficientTensor V W) := by
  rw [completeSpace_iff_isComplete_range isUniformInducing_coords,
    coords.surjective.range_eq]
  exact isComplete_univ

/-- `A ⊗ B` is continuous when `A` is continuous. -/
theorem continuous_map [ContinuousConstSMul ℂ V] {A : V →ₗ[ℂ] V} (hA : Continuous A)
    (B : W →ₗ[ℂ] W) :
    Continuous fun t : CoefficientTensor V W => equiv (TensorProduct.map A B (equiv.symm t)) := by
  refine isInducing_coords.continuous_iff.mpr ?_
  refine continuous_pi fun i => ?_
  have h : (fun t : CoefficientTensor V W =>
      coords (equiv (TensorProduct.map A B (equiv.symm t))) i) =
      fun t => ∑ j, (Module.finBasis ℂ W).repr (B (Module.finBasis ℂ W j)) i •
        A (coords t j) :=
    funext fun t => coords_map A B (equiv.symm t) i
  change Continuous (fun t : CoefficientTensor V W =>
    coords (equiv (TensorProduct.map A B (equiv.symm t))) i)
  rw [h]
  exact continuous_finsetSum _ fun j _ =>
    (hA.comp ((continuous_apply j).comp isInducing_coords.continuous)).fun_const_smul _

omit [IsUniformAddGroup V] in
/-- If linear maps `s a` converge pointwise to the identity, then so do the maps `s a ⊗ 1`. -/
theorem tendsto_rTensor {α : Type*} {l : Filter α} (s : α → V →ₗ[ℂ] V)
    (hs : ∀ v, Tendsto (fun a => s a v) l (𝓝 v)) (t : V ⊗[ℂ] W) :
    Tendsto (fun a => equiv ((s a).rTensor W t)) l (𝓝 (equiv t)) := by
  refine isInducing_coords.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun i => ?_)
  simp only [Function.comp_apply, coords_rTensor]
  exact hs _

end CoefficientTensor

end Langlands.Archimedean.HarishChandraPair
