import Langlands.Representation.CommutingFamilyUniqueness
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# A space isotypic at finitely many commuting factors

Let `G i` (`i` in a finite type `ι`) be monoids acting on a vector space `F` by pairwise
commuting representations `π i`, and let `ρ i` be irreducible representations of `G i` on
`V i` whose self-intertwiners are scalars. If a subspace `W` of `F` is, for each `i`
separately, the sum of the images of the `G i`-equivariant maps `V i → W`, then evaluation
`y ⊗ T ↦ T y` is a linear isomorphism from `(⨂ᵢ V i) ⊗ H` onto `W`, where `H` is the space of
linear maps `⨂ᵢ V i → W` intertwining the action of every `G i` on its own factor with `π i`.
-/

noncomputable section

open scoped Classical TensorProduct

namespace Langlands.TensorIsotypy

open Langlands.RestrictedTensor.CyclicEvaluation Langlands.CommutingFamily Function

universe uk uI uG uV uF uX uY

section Intertwine

variable {k : Type uk} [Field k] {H : Type uG} [Monoid H]
  {X : Type uX} [AddCommGroup X] [Module k X] {Y : Type uY} [AddCommGroup Y] [Module k Y]

/-- A linear map intertwining two representations intertwines their monoid algebra
actions. -/
theorem apply_asAlgebraHom {σ : Representation k H X} {τ : Representation k H Y}
    {T : X →ₗ[k] Y} (hT : ∀ (g : H) (x : X), T (σ g x) = τ g (T x))
    (a : MonoidAlgebra k H) (x : X) :
    T (σ.asAlgebraHom a x) = τ.asAlgebraHom a (T x) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single g c =>
    simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul, hT]

end Intertwine

variable {k : Type uk} [Field k] {ι : Type uI}
  {G : ι → Type uG} [∀ i, Monoid (G i)]
  {V : ι → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (ρ : ∀ i, Representation k (G i) (V i))
  {F : Type uF} [AddCommGroup F] [Module k F]
  (π : ∀ i, Representation k (G i) F) (W : Submodule k F)

/-- The action of `G i` on the factor `i` of `⨂ⱼ V j`. -/
def slotRep (i : ι) : Representation k (G i) (⨂[k] j, V j) :=
  PiTensorProduct.mapMonoidHom.comp
    ((MonoidHom.mulSingle (fun j => Module.End k (V j)) i).comp (ρ i))

theorem slotRep_eq (i : ι) (g : G i) :
    slotRep ρ i g = PiTensorProduct.map (FiniteTensor.slot i (ρ i g)) := by
  change PiTensorProduct.map (Pi.mulSingle i (ρ i g)) = _
  congr 1

theorem slotRep_tprod (i : ι) (g : G i) (y : ∀ j, V j) :
    slotRep ρ i g (PiTensorProduct.tprod k y) =
      PiTensorProduct.tprod k (update y i (ρ i g (y i))) := by
  rw [slotRep_eq, PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp [FiniteTensor.slot]
  · simp [FiniteTensor.slot, hj]

theorem slotRep_asAlgebraHom (i : ι) (a : MonoidAlgebra k (G i)) :
    (slotRep ρ i).asAlgebraHom a =
      PiTensorProduct.map (FiniteTensor.slot i ((ρ i).asAlgebraHom a)) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact ((PiTensorProduct.mapMultilinear k V V).map_update_zero _ i).symm
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, FiniteTensor.slot, FiniteTensor.slot, FiniteTensor.slot,
      PiTensorProduct.map_update_add]
  | single g c =>
    rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single,
      FiniteTensor.slot, PiTensorProduct.map_update_smul, ← FiniteTensor.slot, slotRep_eq]

/-- The linear maps from `⨂ⱼ V j` to `F` with values in `W` that intertwine the action of
every `G i` on the factor `i` with `π i`. -/
def jointIntertwiners : Submodule k ((⨂[k] j, V j) →ₗ[k] F) where
  carrier := {T | (∀ x, T x ∈ W) ∧ ∀ i (g : G i) x, T (slotRep ρ i g x) = π i g (T x)}
  add_mem' := by
    rintro T T' ⟨hT, hT'⟩ ⟨hS, hS'⟩
    exact ⟨fun x => W.add_mem (hT x) (hS x), fun i g x => by
      simp only [LinearMap.add_apply, hT', hS', map_add]⟩
  zero_mem' := ⟨fun _ => W.zero_mem, fun i g x => by simp⟩
  smul_mem' := by
    rintro c T ⟨hT, hT'⟩
    exact ⟨fun x => W.smul_mem c (hT x), fun i g x => by
      simp only [LinearMap.smul_apply, hT', map_smul]⟩

/-- Evaluation `y ⊗ T ↦ T y` on `(⨂ⱼ V j) ⊗ H`, for `H = jointIntertwiners ρ π W`. -/
def jointEval : (⨂[k] j, V j) ⊗[k] jointIntertwiners ρ π W →ₗ[k] F :=
  TensorProduct.lift (LinearMap.compl₂ LinearMap.applyₗ (jointIntertwiners ρ π W).subtype)

@[simp] theorem jointEval_tmul (y : ⨂[k] j, V j) (T : jointIntertwiners ρ π W) :
    jointEval ρ π W (y ⊗ₜ T) = (T : (⨂[k] j, V j) →ₗ[k] F) y := by
  simp [jointEval]

theorem jointEval_mem (z : (⨂[k] j, V j) ⊗[k] jointIntertwiners ρ π W) :
    jointEval ρ π W z ∈ W := by
  induction z using TensorProduct.inductionOn with
  | tmul y T => rw [jointEval_tmul]; exact T.2.1 y
  | add z z' hz hz' => rw [map_add]; exact W.add_mem hz hz'

/-- The `G i`-equivariant linear maps `V i → F` with values in `W`. -/
def factorIntertwiners (i : ι) : Set (V i →ₗ[k] F) :=
  {T | (∀ x, T x ∈ W) ∧ ∀ (g : G i) x, T (ρ i g x) = π i g (T x)}

/-- `w` lies in the image of the vector `x` of `V i` under some `G i`-equivariant map, in the
weak form used here: every element of the monoid algebra killing `x` kills `w`. -/
def IsPureAt (i : ι) (w : F) : Prop :=
  ∃ x : V i, ∀ a : MonoidAlgebra k (G i), (ρ i).asAlgebraHom a x = 0 → (π i).asAlgebraHom a w = 0

variable {ρ π W}

theorem jointIntertwiners_slot_asAlgebraHom {T : (⨂[k] j, V j) →ₗ[k] F}
    (hT : T ∈ jointIntertwiners ρ π W) (i : ι) (a : MonoidAlgebra k (G i))
    (x : ⨂[k] j, V j) :
    T (PiTensorProduct.map (FiniteTensor.slot i ((ρ i).asAlgebraHom a)) x) =
      (π i).asAlgebraHom a (T x) := by
  rw [← slotRep_asAlgebraHom]
  exact apply_asAlgebraHom (hT.2 i) a x

/-- A joint intertwiner turns the tensor product of monoid algebra actions into the product
of the corresponding commuting actions on `F`. -/
theorem jointIntertwiners_map_asAlgebraHom [Fintype ι] (hπ : Commuting π) {T : (⨂[k] j, V j) →ₗ[k] F}
    (hT : T ∈ jointIntertwiners ρ π W) (a : ∀ i, MonoidAlgebra k (G i))
    (x : ⨂[k] j, V j) :
    T (PiTensorProduct.map (fun i => (ρ i).asAlgebraHom (a i)) x) =
      algebraProduct π hπ Finset.univ a (T x) := by
  have key : ∀ S : Finset ι, ∀ y, T (PiTensorProduct.map
      (fun i => if i ∈ S then (ρ i).asAlgebraHom (a i) else LinearMap.id) y) =
      algebraProduct π hπ S a (T y) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro y
      simp [PiTensorProduct.map_id]
    | insert j S hj ih =>
      intro y
      have hfam : (fun i => if i ∈ insert j S then (ρ i).asAlgebraHom (a i) else LinearMap.id) =
          fun i => FiniteTensor.slot j ((ρ j).asAlgebraHom (a j)) i ∘ₗ
            (if i ∈ S then (ρ i).asAlgebraHom (a i) else LinearMap.id) := by
        funext i
        by_cases hi : i = j
        · subst hi
          simp [FiniteTensor.slot, hj]
        · simp [FiniteTensor.slot, hi]
      rw [hfam, PiTensorProduct.map_comp, LinearMap.comp_apply,
        jointIntertwiners_slot_asAlgebraHom hT, ih, algebraProduct_insert π hπ S j hj,
        Module.End.mul_apply]
  simpa using key Finset.univ x

/-- **Injectivity of evaluation.** If every `ρ i` is irreducible with scalar
self-intertwiners, evaluation `(⨂ᵢ V i) ⊗ H → F` is injective. -/
theorem jointEval_injective [Fintype ι] (hπ : Commuting π) [∀ i, (ρ i).IsIrreducible]
    (hS : ∀ i, ∀ φ : (ρ i).IntertwiningMap (ρ i),
      ∃ c : k, φ = c • Representation.IntertwiningMap.id (ρ i)) :
    Function.Injective (jointEval ρ π W) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  let b := fun i => Module.Basis.ofVectorSpace k (V i)
  let B := Basis.piTensorProduct b
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left B z
  suffices hc : c = 0 by simp [hc]
  ext p₀ y
  change ((c p₀ : jointIntertwiners ρ π W) : (⨂[k] j, V j) →ₗ[k] F)
    (PiTensorProduct.tprod k y) = 0
  let f : ∀ i, V i →ₗ[k] V i := fun i => ((b i).coord (p₀ i)).smulRight (y i)
  have hmap : PiTensorProduct.map f = (B.coord p₀).smulRight (PiTensorProduct.tprod k y) := by
    ext v
    simp [f, B, Basis.piTensorProduct_repr_tprod_apply, MultilinearMap.map_smul_univ]
  let s : ∀ i, Finset (V i) := fun i => c.support.image (fun q => b i (q i))
  have hr : ∀ i, ∃ r : MonoidAlgebra k (G i), ∀ w ∈ s i, (ρ i).asAlgebraHom r w = f i w :=
    fun i => exists_asAlgebraHom_eq_on (ρ i) (hS i) (f i) (s i)
  choose r hr using hr
  have hagree : ∀ p ∈ c.support,
      PiTensorProduct.map (fun i => (ρ i).asAlgebraHom (r i)) (B p) =
        (B.coord p₀ (B p)) • PiTensorProduct.tprod k y := by
    intro p hp
    rw [← LinearMap.smulRight_apply, ← hmap, Basis.piTensorProduct_apply,
      PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
    congr 1
    funext i
    exact hr i _ (Finset.mem_image_of_mem _ hp)
  have h0 := congrArg (algebraProduct π hπ Finset.univ r) (LinearMap.mem_ker.mp hz)
  rw [map_zero, map_finsuppSum, map_finsuppSum, Finsupp.sum] at h0
  have hterm : ∀ p ∈ c.support,
      algebraProduct π hπ Finset.univ r (jointEval ρ π W (B p ⊗ₜ c p)) =
        (if p = p₀ then ((c p₀ : jointIntertwiners ρ π W) : (⨂[k] j, V j) →ₗ[k] F)
          (PiTensorProduct.tprod k y) else 0) := by
    intro p hp
    rw [jointEval_tmul, ← jointIntertwiners_map_asAlgebraHom hπ (c p).2, hagree p hp, map_smul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with h
    · subst h
      simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
  split_ifs at h0 with hp₀
  · exact h0
  · rw [Finsupp.notMem_support_iff.mp hp₀]
    rfl

/-- `W` is stable under the actions `π i` when it is spanned by the images of
`G i`-equivariant maps. -/
theorem apply_mem_of_le_iSup {i : ι}
    (hiso : W ≤ ⨆ T ∈ factorIntertwiners ρ π W i, LinearMap.range T)
    (g : G i) {w : F} (hw : w ∈ W) : π i g w ∈ W := by
  let U := ⨆ T ∈ factorIntertwiners ρ π W i, LinearMap.range T
  have hUW : U ≤ W := iSup₂_le fun T hT => by
    rintro _ ⟨x, rfl⟩
    exact hT.1 x
  have hU : U ≤ U.comap (π i g) := iSup₂_le fun T hT => by
    rintro _ ⟨x, rfl⟩
    change π i g (T x) ∈ U
    rw [← hT.2 g x]
    exact (le_iSup₂ (f := fun T (_ : T ∈ factorIntertwiners ρ π W i) => LinearMap.range T) T hT)
      (LinearMap.mem_range_self T (ρ i g x))
  exact hUW (hU (hiso hw))

theorem asAlgebraHom_mem_of_le_iSup {i : ι}
    (hiso : W ≤ ⨆ T ∈ factorIntertwiners ρ π W i, LinearMap.range T)
    (a : MonoidAlgebra k (G i)) {w : F} (hw : w ∈ W) : (π i).asAlgebraHom a w ∈ W := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply]; exact W.add_mem ha hb
  | single g c =>
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
    exact W.smul_mem c (apply_mem_of_le_iSup hiso g hw)

theorem algebraProduct_mem (hπ : Commuting π)
    (hiso : ∀ i, W ≤ ⨆ T ∈ factorIntertwiners ρ π W i, LinearMap.range T)
    (S : Finset ι) (a : ∀ i, MonoidAlgebra k (G i)) {w : F} (hw : w ∈ W) :
    algebraProduct π hπ S a w ∈ W := by
  induction S using Finset.induction_on with
  | empty => simpa using hw
  | insert j S hj ih =>
    rw [algebraProduct_insert π hπ S j hj, Module.End.mul_apply]
    exact asAlgebraHom_mem_of_le_iSup (hiso j) _ ih

/-- **Decomposition at one factor.** Every vector of `W` is a finite sum of vectors
`π i (a) w` that are pure at `i`. -/
theorem mem_span_isPureAt [∀ i, (ρ i).IsIrreducible]
    (hS : ∀ i, ∀ φ : (ρ i).IntertwiningMap (ρ i),
      ∃ c : k, φ = c • Representation.IntertwiningMap.id (ρ i))
    (i : ι) (hiso : W ≤ ⨆ T ∈ factorIntertwiners ρ π W i, LinearMap.range T)
    {w : F} (hw : w ∈ W) :
    w ∈ Submodule.span k
      {u | ∃ a : MonoidAlgebra k (G i), u = (π i).asAlgebraHom a w ∧ IsPureAt ρ π i u} := by
  have hw' := hiso hw
  rw [iSup_subtype', Submodule.mem_iSup_iff_exists_finset] at hw'
  obtain ⟨s, hs⟩ := hw'
  rw [Submodule.mem_iSup_finset_iff_exists_sum] at hs
  obtain ⟨μ, hμ⟩ := hs
  have hx : ∀ T : factorIntertwiners ρ π W i, ∃ x, (T : V i →ₗ[k] F) x = μ T :=
    fun T => LinearMap.mem_range.mp (μ T).2
  choose x hx using hx
  have hwsum : w = ∑ T ∈ s, (T : V i →ₗ[k] F) (x T) := by
    rw [← hμ]
    exact Finset.sum_congr rfl fun T _ => (hx T).symm
  let e := Module.Basis.ofVectorSpace k (V i)
  let Q : Finset _ := s.biUnion fun T => (e.repr (x T)).support
  have ha : ∀ q, ∃ a : MonoidAlgebra k (G i), ∀ v ∈ s.image x,
      (ρ i).asAlgebraHom a v = ((e.coord q).smulRight (e q)) v :=
    fun q => exists_asAlgebraHom_eq_on (ρ i) (hS i) _ (s.image x)
  choose a ha using ha
  have hcomp : ∀ q, (π i).asAlgebraHom (a q) w =
      (∑ T ∈ s, e.repr (x T) q • (T : V i →ₗ[k] F)) (e q) := by
    intro q
    rw [hwsum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [← apply_asAlgebraHom T.2.2, ha q _ (Finset.mem_image_of_mem _ hT),
      LinearMap.smulRight_apply, Module.Basis.coord_apply, map_smul, LinearMap.smul_apply]
  have hpure : ∀ q, IsPureAt ρ π i ((π i).asAlgebraHom (a q) w) := by
    intro q
    refine ⟨e q, fun a' ha' => ?_⟩
    rw [hcomp q, ← apply_asAlgebraHom (T := ∑ T ∈ s, e.repr (x T) q • (T : V i →ₗ[k] F))
      (fun g y => ?_), ha', map_zero]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun T _ => by rw [T.2.2 g y]
  have hsum : w = ∑ q ∈ Q, (π i).asAlgebraHom (a q) w := by
    simp_rw [hcomp, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_comm]
    conv_lhs => rw [hwsum]
    refine Finset.sum_congr rfl fun T hT => ?_
    simp_rw [← map_smul, ← map_sum]
    congr 1
    have hsub : (e.repr (x T)).support ⊆ Q :=
      Finset.subset_biUnion_of_mem (fun T => (e.repr (x T)).support) hT
    conv_lhs => rw [← e.linearCombination_repr (x T)]
    rw [Finsupp.linearCombination_apply]
    exact Finsupp.sum_of_support_subset _ hsub _ (fun q _ => zero_smul k (e q))
  have hmem : ∑ q ∈ Q, (π i).asAlgebraHom (a q) w ∈ Submodule.span k
      {u | ∃ a : MonoidAlgebra k (G i), u = (π i).asAlgebraHom a w ∧ IsPureAt ρ π i u} :=
    Submodule.sum_mem _ fun q _ => Submodule.subset_span ⟨a q, rfl, hpure q⟩
  rwa [← hsum] at hmem

/-- Purity at `j` is preserved by the actions at the other factors. -/
theorem IsPureAt.asAlgebraHom (hπ : Commuting π) {i j : ι} (hij : i ≠ j) {w : F}
    (h : IsPureAt ρ π j w) (a : MonoidAlgebra k (G i)) :
    IsPureAt ρ π j ((π i).asAlgebraHom a w) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, fun b hb => ?_⟩
  have hc := LinearMap.congr_fun (algebra_commute π hπ (Ne.symm hij) b a).eq w
  change (π j).asAlgebraHom b ((π i).asAlgebraHom a w) =
    (π i).asAlgebraHom a ((π j).asAlgebraHom b w) at hc
  rw [hc, hx b hb, map_zero]

/-- **Decomposition at finitely many factors.** -/
theorem mem_span_isPureAt_finset (hπ : Commuting π) [∀ i, (ρ i).IsIrreducible]
    (hS : ∀ i, ∀ φ : (ρ i).IntertwiningMap (ρ i),
      ∃ c : k, φ = c • Representation.IntertwiningMap.id (ρ i))
    (hiso : ∀ i, W ≤ ⨆ T ∈ factorIntertwiners ρ π W i, LinearMap.range T)
    (J : Finset ι) {w : F} (hw : w ∈ W) :
    w ∈ Submodule.span k {u | u ∈ W ∧ ∀ j ∈ J, IsPureAt ρ π j u} := by
  induction J using Finset.induction_on generalizing w with
  | empty => exact Submodule.subset_span ⟨hw, by simp⟩
  | insert i J hi ih =>
    refine (Submodule.span_le.mpr ?_) (ih hw)
    rintro u ⟨huW, hu⟩
    refine (Submodule.span_mono ?_) (mem_span_isPureAt hS i (hiso i) huW)
    rintro _ ⟨a, rfl, hpure⟩
    refine ⟨asAlgebraHom_mem_of_le_iSup (hiso i) a huW, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hpure
    · exact (hu j hj).asAlgebraHom hπ ((ne_of_mem_of_not_mem hj hi).symm) a

/-- **Assembly.** A vector of `W` that is pure at every factor is the value of a joint
intertwiner at a pure tensor. -/
theorem mem_range_jointEval_of_isPureAt [Fintype ι] (hπ : Commuting π) [∀ i, (ρ i).IsIrreducible]
    (hiso : ∀ i, W ≤ ⨆ T ∈ factorIntertwiners ρ π W i, LinearMap.range T)
    {w : F} (hw : w ∈ W) (hpure : ∀ j, IsPureAt ρ π j w) :
    w ∈ LinearMap.range (jointEval ρ π W) := by
  by_cases hw0 : w = 0
  · rw [hw0]
    exact Submodule.zero_mem _
  choose x hx using hpure
  have hx0 : ∀ j, x j ≠ 0 := by
    intro j hj
    apply hw0
    have h := hx j 1 (by rw [hj, map_zero])
    simpa using h
  have hsurj : ∀ j (y : V j), ∃ a : MonoidAlgebra k (G j), (ρ j).asAlgebraHom a (x j) = y :=
    fun j y => exists_asAlgebraHom_apply_eq (ρ j) (hx0 j) y
  choose sec hsec using hsurj
  have hK : ∀ (a : ∀ j, MonoidAlgebra k (G j)) (y : ∀ j, V j),
      (∀ j, (ρ j).asAlgebraHom (a j) (x j) = y j) →
      algebraProduct π hπ Finset.univ (fun j => sec j (y j)) w =
        algebraProduct π hπ Finset.univ a w := by
    intro a y hay
    apply algebraProduct_congr_eval
    intro j _
    have h := hx j (sec j (y j) - a j)
      (by rw [map_sub, LinearMap.sub_apply, hsec, hay, sub_self])
    rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
  have hErase : ∀ (a : ∀ j, MonoidAlgebra k (G j)) (j : ι) (c : MonoidAlgebra k (G j)),
      algebraProduct π hπ Finset.univ (update a j c) w =
        algebraProduct π hπ (Finset.univ.erase j) a ((π j).asAlgebraHom c w) := by
    intro a j c
    rw [algebraProduct_erase_right π hπ Finset.univ j (Finset.mem_univ j), Module.End.mul_apply,
      update_self, algebraProduct_congr π hπ (a := update a j c) (b := a)
        (fun l hl => update_of_ne (Finset.ne_of_mem_erase hl) _ _)]
  have hupd : ∀ (y : ∀ j, V j) (j : ι) (c : MonoidAlgebra k (G j)) (u : V j),
      (ρ j).asAlgebraHom c (x j) = u →
      algebraProduct π hπ Finset.univ (fun l => sec l (update y j u l)) w =
        algebraProduct π hπ (Finset.univ.erase j) (fun l => sec l (y l))
          ((π j).asAlgebraHom c w) := by
    intro y j c u hc
    rw [← hErase, hK (update (fun l => sec l (y l)) j c) (update y j u)]
    intro l
    by_cases hl : l = j
    · subst hl
      simp [hc]
    · simp [hl, hsec]
  let μ : MultilinearMap k V F :=
    { toFun := fun y => algebraProduct π hπ Finset.univ (fun j => sec j (y j)) w
      map_update_add' := by
        intro inst y j u u'
        obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
        rw [hupd y j (sec j u + sec j u') (u + u') (by rw [map_add, LinearMap.add_apply, hsec, hsec]),
          hupd y j (sec j u) u (hsec j u), hupd y j (sec j u') u' (hsec j u'), map_add,
          LinearMap.add_apply, map_add]
      map_update_smul' := by
        intro inst y j c u
        obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
        rw [hupd y j (c • sec j u) (c • u) (by rw [map_smul, LinearMap.smul_apply, hsec]),
          hupd y j (sec j u) u (hsec j u), map_smul, LinearMap.smul_apply, map_smul] }
  let T : (⨂[k] j, V j) →ₗ[k] F := PiTensorProduct.lift μ
  have hTt : ∀ y, T (PiTensorProduct.tprod k y) =
      algebraProduct π hπ Finset.univ (fun j => sec j (y j)) w := fun y =>
    PiTensorProduct.lift.tprod y
  have hTW : ∀ z, T z ∈ W := by
    intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r y =>
      rw [map_smul, hTt]
      exact W.smul_mem r (algebraProduct_mem hπ hiso _ _ hw)
    | add z z' hz hz' => rw [map_add]; exact W.add_mem hz hz'
  have hTeq : ∀ i (g : G i), T ∘ₗ slotRep ρ i g = π i g ∘ₗ T := by
    intro i g
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply]
    rw [slotRep_tprod, hTt, hTt, apply_algebraProduct π hπ Finset.univ _ i g w,
      Finset.insert_eq_of_mem (Finset.mem_univ i), ite_eq_left (Finset.mem_univ i)]
    apply hK
    intro l
    by_cases hl : l = i
    · subst hl
      simp [hsec, map_mul]
    · simp [hl, hsec]
  have hTmem : T ∈ jointIntertwiners ρ π W :=
    ⟨hTW, fun i g z => LinearMap.congr_fun (hTeq i g) z⟩
  refine ⟨PiTensorProduct.tprod k x ⊗ₜ ⟨T, hTmem⟩, ?_⟩
  rw [jointEval_tmul]
  change T (PiTensorProduct.tprod k x) = w
  rw [hTt, hK (fun _ => 1) x (fun j => by simp)]
  simp only [algebraProduct, map_one]
  rw [Finset.noncommProd_eq_pow_card _ _ _ 1 (fun _ _ => rfl), one_pow]
  rfl

/-- **Surjectivity of evaluation onto `W`.** -/
theorem range_jointEval [Fintype ι] (hπ : Commuting π) [∀ i, (ρ i).IsIrreducible]
    (hS : ∀ i, ∀ φ : (ρ i).IntertwiningMap (ρ i),
      ∃ c : k, φ = c • Representation.IntertwiningMap.id (ρ i))
    (hiso : ∀ i, W ≤ ⨆ T ∈ factorIntertwiners ρ π W i, LinearMap.range T) :
    LinearMap.range (jointEval ρ π W) = W := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact jointEval_mem ρ π W z
  · intro w hw
    refine (Submodule.span_le.mpr ?_) (mem_span_isPureAt_finset hπ hS hiso Finset.univ hw)
    rintro u ⟨huW, hu⟩
    exact mem_range_jointEval_of_isPureAt hπ hiso huW fun j => hu j (Finset.mem_univ j)

end Langlands.TensorIsotypy
