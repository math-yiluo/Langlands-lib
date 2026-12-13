import Langlands.BaseChange.Unitary.SimilitudeRationalClasses
import Langlands.ClassFieldTheory.Global.Artin.IdeleNormComparison
import Langlands.ClassFieldTheory.Global.Artin.FiniteArtinUnramified
import Langlands.ClassFieldTheory.Local.NormExistenceFiniteSupport
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryRegularLocalProof
import Langlands.Global.AdelicFunctoriality.CompletedTensorComparisonProof
import Langlands.Global.CompletionPadic

/-! # Supported representatives of the quadratic obstruction -/

noncomputable section

namespace Langlands.BaseChange.Unitary

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.ClassFieldTheory.Global
open scoped NumberField TensorProduct FiniteExtension

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

private local instance quadraticAbelian {F E : Type} [Field F] [Field E] [CharZero F]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] : IsAbelianGalois F E where
  is_comm := ⟨fun x y => (IsCyclic.commGroup (α := E ≃ₐ[F] E)).mul_comm x y⟩

variable {k K P : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Field P] [NumberField P] [Algebra k K] [Algebra K P] [Algebra.IsQuadraticExtension K P]
  [FiniteDimensional K P]

local notation "ob" => similitudeObstructionOfIdele k K P
local notation "symb" => Artin.arithmeticFiniteArtin K P

/-- A nonsplit quadratic tensor factor has a nontrivial one-place Artin symbol. -/
theorem exists_local_artin_ne_one (w : Langlands.Global.FinitePlace K)
    (h : ¬Nonempty (P →ₐ[K] FiniteCompletion K w)) :
    ∃ x, symb (finiteClassInclusion K w x) ≠ 1 := by
  let E := FiniteCompletion K w ⊗[K] P
  have hq := Algebra.IsQuadraticExtension.finrank_eq_two K P
  have hf := (CentralSimple.nonempty_algHom_or_isField_tensor hq (FiniteCompletion K w)).resolve_left h
  let : Field E := ((Algebra.TensorProduct.comm K P (FiniteCompletion K w)).toMulEquiv.isField_congr.mp hf).toField
  have hdim : Module.finrank (FiniteCompletion K w) E = 2 := by
    unfold E
    rw [Module.finrank_baseChange, hq]
  let : Algebra.IsQuadraticExtension (FiniteCompletion K w) E := ⟨hdim⟩
  have hi := ClassFieldTheory.Local.normSubgroup_index_eq_finrank (CompletionPadic.padicField w) E
  by_contra! ht
  have he : LocalClassField.normSubgroup (FiniteCompletion K w) E = ⊤ := by
    apply top_unique
    intro x _
    exact (Artin.arithmeticFiniteArtin_finiteClassInclusion_eq_one_iff w x).mp (ht x)
  change (LocalClassField.normSubgroup (FiniteCompletion K w) E).index = _ at hi
  rw [he, Subgroup.index_top] at hi
  exact (by decide : (1 : ℕ) ≠ 2) (hi.trans hdim)

private theorem obstruction_eq_of_artin_eq {x y : Ideles K}
    (h : symb (QuotientGroup.mk x) = symb (QuotientGroup.mk y)) : ob x = ob y := by
  have hk : (QuotientGroup.mk (x / y) : IdeleClasses K) ∈ (symb).ker := by
    rw [MonoidHom.mem_ker, QuotientGroup.mk_div, map_div, h, div_self']
  rw [Artin.arithmeticFiniteArtin_ker_ideleClassNorm] at hk
  obtain ⟨c, hc⟩ := hk
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective c
  have hp : x / y / (ideleNorm (K := K) (L := P) b) ∈
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K := QuotientGroup.eq_iff_div_mem.mp hc.symm
  apply QuotientGroup.eq_iff_div_mem.mpr
  exact Subgroup.mem_sup.mpr ⟨_, Subgroup.mem_sup.mpr
    ⟨_, hp, _, ⟨b, rfl⟩, div_mul_cancel _ _⟩, 1, Subgroup.one_mem _, mul_one _⟩

omit [NumberField k] in
private theorem supported_finiteInclusion (v : Langlands.Global.FinitePlace k)
    (w : FinitePlacesAbove K v) (x : (FiniteCompletion K w.val)ˣ) :
    IsSimilitudeIdeleAt k K v (finiteIdeleInclusion K w.val x) := by
  classical
  refine ⟨fun _ => Units.ext rfl, fun p hp => Units.ext ?_⟩
  have h : p ≠ w.val := by
    rintro rfl
    exact hp (finitePlacesAbove_under v w)
  exact Pi.mulSingle_eq_of_ne h x.val

/-- A nonsplit place above `v` suffices to realize all obstruction classes of order two. -/
theorem exists_supported_of_nonsplit {v : Langlands.Global.FinitePlace k}
    (w : FinitePlacesAbove K v) (h : ¬Nonempty (P →ₐ[K] FiniteCompletion K w.val))
    (b : SimilitudeNormObstruction k K P) :
    ∃ x : Ideles K, IsSimilitudeIdeleAt k K v x ∧ ob x = b := by
  by_cases hb : b = 1
  · exact ⟨1, ⟨fun _ => map_one _, fun _ _ => map_one _⟩, hb.symm⟩
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  have hy : symb (QuotientGroup.mk y) ≠ 1 := by
    intro he
    apply hb
    exact obstruction_eq_of_artin_eq (k := k) (P := P) (y := 1)
      (by rw [QuotientGroup.mk_one, map_one, he])
  obtain ⟨x, hx⟩ := exists_local_artin_ne_one w.val h
  have hc : Nat.card (P ≃ₐ[K] P) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
  refine ⟨_, supported_finiteInclusion v w x, obstruction_eq_of_artin_eq ?_⟩
  exact ((Nat.card_eq_two_iff' (1 : P ≃ₐ[K] P)).mp hc).unique hx hy

/-- If the CM field does not map to the product of fixed-algebra completions,
there is a nonsplit factor available for the quadratic symbol. -/
theorem exists_supported_of_no_embedding {M : Type} [Field M] [Algebra k M] [Algebra M P]
    [Algebra k P] [IsScalarTower k M P] [IsScalarTower k K P]
    {v : Langlands.Global.FinitePlace k}
    (h : ¬Nonempty (M →ₐ[k] K ⊗[k] (FiniteCompletion k v)))
    (b : SimilitudeNormObstruction k K P) :
    ∃ x : Ideles K, IsSimilitudeIdeleAt k K v x ∧ ob x = b := by
  by_contra ht
  have hw (w : FinitePlacesAbove K v) : Nonempty (P →ₐ[K] FiniteCompletion K w.val) :=
    Classical.byContradiction fun hn => ht (exists_supported_of_nonsplit w hn b)
  let e := AlgEquiv.ofBijective (finiteTensorMap (L := K) v) ((completedTensorComparison k K).1 v)
  let f (w : FinitePlacesAbove K v) : M →ₐ[k] FiniteCompletion K w.val :=
    ((hw w).some.restrictScalars k).comp (Algebra.algHom k M P)
  apply h
  exact ⟨(Algebra.TensorProduct.comm k (FiniteCompletion k v) K).toAlgHom.comp
    ((e.symm.toAlgHom.restrictScalars k).comp (AlgHom.pi f))⟩

end Langlands.BaseChange.Unitary
