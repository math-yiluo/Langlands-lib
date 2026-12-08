import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedCoefficientEmbedding
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockUniformGrowth
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesContinuation

/-! # The image of an induced coefficient embedding -/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor BlockUniformGrowth

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B C D : BlockShape N}
  {s : Fin B.length → ℂ}
  {V : ∀ i, Submodule ℂ (GeneralLinear (B.size i) F → ℂ)}
  (T : TransferData F B s V) (κ : CompactFactor F N)

/-- The span of products of functions from the block coefficient images. -/
def LeviTensor.TransferData.leviImage : Submodule ℂ (B.Levi F → ℂ) :=
  leviSpan (fun i => (T.U i).map (T.L i))

/-- An invariant function with the prescribed compact Levi slices is the coefficient transfer. -/
theorem TransferData.transfer_eq_of_compactSlice {f h : GeneralLinear N F → ℂ}
    (hU : ∀ u ∈ B.unipotentSubgroup F, ∀ g, h (u * g) = h g)
    (hs : ∀ k ∈ unitaryCompact F N, slice B s h k = tensorOp T.L (slice B s f k)) :
    T.transfer κ f = h := by
  funext g
  rw [T.transfer_apply, ← hs _ (κ.part_mem g), apply_eq_slice_part s κ hU g]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A map into the ambient induction factors through the coefficient embedding if its
values are invariant under the coarse unipotent radical and their coarse slices at the
identity lie in the span of products of functions from the block map images. -/
theorem TransferData.exists_factor_of_slice_mem
    {π : Blocks F B} {ρ : Blocks F C} {δ : Blocks F D}
    {a : Fin C.length → ℂ} {b : Fin D.length → ℂ}
    (hU : ∀ i, T.U i = (π i).KFinite)
    (hS : inducedKFinite π s ≤ T.S)
    (hV : ∀ f ∈ T.S, T.transfer κ f ∈ inducedSpace δ b)
    (hi : ∀ i, Set.InjOn (T.L i) (T.U i : Set (GeneralLinear (B.size i) F → ℂ)))
    (P : InducedMap ρ a δ b)
    (hP : ∀ f, ∀ u ∈ B.unipotentSubgroup F, ∀ g,
      (P.1 f).val (u * g) = (P.1 f).val g)
    (hs : ∀ f, slice B s (P.1 f).val 1 ∈ T.leviImage) :
    ∃ Q : InducedMap ρ a π s,
      ∀ f, (T.inducedMap κ hS hV).1 (Q.1 f) = P.1 f := by
  let Im (i : Fin B.length) := (T.U i).map (T.L i)
  let Rng := LinearMap.range ((inducedKFinite δ b).subtype.comp P.1)
  have hleft (i : Fin B.length) :
      ∃ R : (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ] T.U i,
        R.comp ((T.L i).comp (T.U i).subtype) = LinearMap.id := by
    refine LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr ?_)
    intro x y hxy
    exact Subtype.ext (hi i x.2 y.2 hxy)
  choose R₀ hR₀ using hleft
  let R (i : Fin B.length) := (T.U i).subtype.comp (R₀ i)
  have hR (i : Fin B.length) (v : GeneralLinear (B.size i) F → ℂ) (hv : v ∈ T.U i) :
      R i (T.L i v) = v :=
    congrArg Subtype.val (LinearMap.congr_fun (hR₀ i) ⟨v, hv⟩)
  have hRt (i : Fin B.length) (v : GeneralLinear (B.size i) F → ℂ)
      (hv : v ∈ T.U i) (k : GeneralLinear (B.size i) F) (hk : k ∈ unitaryCompact F (B.size i)) :
      (fun t => v (t * k)) ∈ T.U i := by
    rw [hU i] at hv ⊢
    have hv' := ((π i).gkRep (compactToUnitary ⟨k, hk⟩) ⟨v, hv⟩).2
    change (fun t => v (t * Unitary.toUnits (compactToUnitary ⟨k, hk⟩))) ∈ _ at hv'
    simpa only [toUnits_compactToUnitary] using hv'
  have hRd (i : Fin B.length) (v : GeneralLinear (B.size i) F → ℂ)
      (hv : v ∈ T.U i) (Y : Matrix (Fin (B.size i)) (Fin (B.size i)) F) :
      rightDerivative (matrixModel F (B.size i)) Y v ∈ T.U i := by
    rw [hU i] at hv ⊢
    rw [← blockDerivative_apply_coe (π i) Y ⟨v, hv⟩]
    exact (blockDerivative (π i) Y ⟨v, hv⟩).2
  obtain ⟨hPK, hPL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp P.2
  let back : TransferData F B s (fun i => (π i).KFinite) := {
    S := Rng
    U := Im
    L := R
    smooth := by
      rintro _ ⟨f, rfl⟩
      exact (P.1 f).2.1.1
    translate := by
      rintro _ ⟨f, rfl⟩ k hk
      let k₀ := compactToUnitary (⟨k, hk⟩ : unitaryCompact F N)
      refine ⟨inducedRep ρ a k₀ f, ?_⟩
      change (P.1 (inducedRep ρ a k₀ f)).val =
        Whittaker.rightTranslation ℂ (GeneralLinear N F) k (P.1 f).val
      rw [hPK]
      change Whittaker.rightTranslation ℂ (GeneralLinear N F) (Unitary.toUnits k₀) (P.1 f).val = _
      rw [show Unitary.toUnits k₀ = k from toUnits_compactToUnitary ⟨k, hk⟩]
    derivative := by
      rintro _ ⟨f, rfl⟩ X
      refine ⟨inducedLie ρ a ((1 : ℂ) ⊗ₜ[ℝ] X) f, ?_⟩
      change (P.1 (inducedLie ρ a ((1 : ℂ) ⊗ₜ[ℝ] X) f)).val =
        rightDerivative (matrixModel F N) X (P.1 f).val
      rw [hPL]
      exact kFiniteLie_one_tmul_apply_coe _ _ _ _ X (P.1 f)
    invariant := by
      rintro _ ⟨f, rfl⟩
      exact hP f
    finite := by
      rintro _ ⟨f, rfl⟩
      exact (mem_kFiniteVectors_iff _ _ _).mp (P.1 f).2.2
    slice_mem := by
      rintro _ ⟨f, rfl⟩
      exact hs f
    smooth_U := by
      rintro i _ ⟨v, hv, rfl⟩
      exact T.smooth_V i _ (T.mem_L i v hv)
    smooth_V := fun i v hv => (π i).smooth v hv.1
    mem_L := by
      rintro i _ ⟨v, hv, rfl⟩
      rw [hR i v hv, ← hU i]
      exact hv
    translate_L := by
      rintro i _ ⟨v, hv, rfl⟩ k hk
      rw [← T.translate_L i v hv k hk, hR _ _ (hRt i v hv k hk), hR i v hv]
    derivative_L := by
      rintro i _ ⟨v, hv, rfl⟩ Y
      rw [← T.derivative_L i v hv Y, hR _ _ (hRd i v hv Y), hR i v hv] }
  have hiback (i : Fin B.length) (v : GeneralLinear (B.size i) F → ℂ) (hv : v ∈ back.U i) :
      T.L i (back.L i v) = v := by
    obtain ⟨w, hw, rfl⟩ := hv
    exact congrArg (T.L i) (hR i w hw)
  let Q : inducedKFinite ρ a →ₗ[ℂ] inducedKFinite π s :=
    (back.transfer κ |>.comp ((inducedKFinite δ b).subtype.comp P.1)).codRestrict _
      (fun f => back.transfer_mem_inducedKFinite κ ⟨f, rfl⟩)
  let E := T.inducedMap κ hS hV
  have he (f : inducedKFinite ρ a) : E.1 (Q f) = P.1 f :=
    Subtype.ext (back.transfer_transfer κ T hiback (show (P.1 f).val ∈ back.S from ⟨f, rfl⟩))
  have hinjE : Function.Injective E.1 := by
    intro f g h
    exact Subtype.ext (T.transfer_injOn κ hi (hS f.2) (hS g.2) (congrArg Subtype.val h))
  have hQ : Q ∈ HarishChandraPair.coefficientIntertwiners
      (inducedRep ρ a) (inducedLie ρ a) (inducedRep π s) (inducedLie π s) := by
    obtain ⟨hEK, hEL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp E.2
    apply HarishChandraPair.mem_coefficientIntertwiners.mpr
    constructor
    · intro k f
      apply hinjE
      rw [he, hEK, he, hPK]
    · intro X f
      apply hinjE
      rw [he, hEL, he, hPL]
  exact ⟨⟨Q, hQ⟩, he⟩

end Langlands.NormalizedIntertwining.Archimedean
