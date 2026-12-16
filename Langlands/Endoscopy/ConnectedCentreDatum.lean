import Langlands.Endoscopy.Nonstandard.PairedRootData
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Isomorphisms

/-! # A regular embedding with the original maximal torus as auxiliary torus -/

noncomputable section

namespace Langlands.Endoscopy.ConnectedCentreDatum

open Nonstandard Module Function Set Submodule

universe u v

variable (D : BasedDatum.{u,v,v})

/-- The root lattice of the original datum. -/
abbrev Q := D.datum.rootSpan ℤ

/-- Coordinates `(q,x)` represent the pair of characters `(q+x,x)` agreeing on the centre. -/
abbrev X := Q D × D.X

/-- Cocharacters of the auxiliary datum. -/
abbrev Y := Dual ℤ (X D)

/-- Restriction to the original torus. -/
def restrict : X D →ₗ[ℤ] D.X :=
  (Q D).subtype.comp (LinearMap.fst _ _ _) + LinearMap.snd _ _ _

/-- The induced inclusion on cocharacters. -/
def embed : D.Y →ₗ[ℤ] Y D := (restrict D).dualMap.comp D.datum.toLinearMap.flip

theorem restrict_surjective : Surjective (restrict D) := by
  intro x
  exact ⟨(0, x), zero_add x⟩

theorem embed_injective : Injective (embed D) := by
  intro y z h
  apply D.datum.flip.toPerfPair.injective
  ext x
  obtain ⟨p, rfl⟩ := restrict_surjective D x
  exact DFunLike.congr_fun h p

/-- The new root has zero second coordinate. -/
def root (i : D.I) : X D := (D.datum.rootSpanMem ℤ i, 0)

@[simp] theorem restrict_root (i : D.I) : restrict D (root D i) = D.datum.root i :=
  add_zero _

theorem root_injective : Injective (root D) := by
  intro i j h
  exact D.datum.root.injective (by rw [← restrict_root D, h, restrict_root])

@[simp] theorem embed_root (i : D.I) (y : D.Y) :
    embed D y (root D i) = D.datum.toLinearMap (D.datum.root i) y := by
  change D.datum.toLinearMap (restrict D (root D i)) y = _
  rw [restrict_root]

/-- The root datum with unchanged reflection permutations and embedded coroots. -/
def datum : RootDatum D.I (X D) (Y D) where
  toLinearMap := Dual.eval ℤ (X D)
  root := ⟨root D, root_injective D⟩
  coroot := ⟨_, (embed_injective D).comp D.datum.coroot.injective⟩
  reflectionPerm := D.datum.reflectionPerm
  root_coroot_two i := (embed_root D i _).trans (D.datum.root_coroot_two i)
  reflectionPerm_root i j := by
    change root D j - embed D (D.datum.coroot i) (root D j) • root D i = root D _
    rw [embed_root]
    apply Prod.ext
    · exact Subtype.ext (D.datum.reflectionPerm_root i j)
    · simp [root]
  reflectionPerm_coroot i j := by
    change embed D (D.datum.coroot j) - embed D (D.datum.coroot j) (root D i) •
      embed D (D.datum.coroot i) = embed D (D.datum.coroot _)
    rw [embed_root, ← map_smul, ← map_sub, D.datum.reflectionPerm_coroot]

/-- The morphism of root data induced contravariantly by the torus inclusion. -/
def hom : RootPairing.Hom (datum D) D.datum where
  weightMap := restrict D
  coweightMap := embed D
  indexEquiv := Equiv.refl _
  weight_coweight_transpose := rfl
  root_weightMap := funext (restrict_root D)
  coroot_coweightMap := rfl

instance reduced : (datum D).IsReduced := by
  refine ⟨fun i j h => ?_⟩
  have h' : ¬ LinearIndependent ℤ ![D.datum.root i, D.datum.root j] := by
    intro hi
    apply h
    apply LinearIndependent.of_comp (restrict D)
    have he : (restrict D) ∘ ![(datum D).root i, (datum D).root j] =
        ![D.datum.root i, D.datum.root j] := by
      funext k
      fin_cases k
      · exact restrict_root D i
      · exact restrict_root D j
    rwa [he]
  rcases RootPairing.IsReduced.eq_or_eq_neg i j h' with he | he
  · exact Or.inl (congrArg (datum D).root (D.datum.root.injective he))
  · exact Or.inr (Prod.ext (Subtype.ext he) (show (0 : D.X) = -0 from neg_zero.symm))

private theorem span_simple :
    span ℤ ((datum D).root '' D.base.support) = LinearMap.range (LinearMap.inl ℤ (Q D) D.X) := by
  rw [← Submodule.map_top, ← D.base.spanIntRootSupport, Submodule.map_span, ← Set.image_comp]
  rfl

/-- The original simple indices give a base of the auxiliary datum. -/
def base : (datum D).Base := by
  apply RootPairing.Base.mkOfPairwiseLEZero (datum D) (s := D.base.support)
  · apply LinearIndependent.of_comp (restrict D)
    exact (show (restrict D) ∘ (fun i : D.base.support => (datum D).root i) =
      (fun i : D.base.support => D.datum.root i) from funext fun i => restrict_root D i) ▸
        D.base.linearIndepOn_root
  · intro i hi j hj hij
    have he : (datum D).pairingIn ℤ i j = D.datum.pairingIn ℤ i j := by
      apply (show Injective (algebraMap ℤ ℤ) from fun _ _ h => h)
      rw [RootPairing.algebraMap_pairingIn, RootPairing.algebraMap_pairingIn]
      exact embed_root D i (D.datum.coroot j)
    rw [he]
    exact D.base.pairingIn_le_zero_of_ne hij hi hj
  · intro i
    have h := Submodule.mem_map_of_mem (f := embed D) (D.base.coroot_mem_span_int i)
    rw [Submodule.map_span, ← Set.image_comp] at h
    exact h
  · intro i
    rw [span_simple]
    exact ⟨D.datum.rootSpanMem ℤ i, rfl⟩

/-- The based root datum for the regular embedding. -/
def auxiliary : BasedDatum.{u,v,v} where
  I := D.I
  X := X D
  Y := Y D
  datum := datum D
  base := base D

/-- Pairs of characters having the same restriction modulo roots. -/
def compatible : Submodule ℤ (D.X × D.X) :=
  LinearMap.ker ((Q D).mkQ.comp (LinearMap.fst _ _ _ - LinearMap.snd _ _ _))

/-- The character lattice is the fibre product over the character group of the centre. -/
def pullbackEquiv : X D ≃ₗ[ℤ] compatible D where
  toFun p := ⟨(restrict D p, p.2), by
    change Submodule.Quotient.mk (p.1.val + p.2 - p.2) = (0 : D.X ⧸ Q D)
    rw [add_sub_cancel_right, Submodule.Quotient.mk_eq_zero]
    exact p.1.property⟩
  invFun z := (⟨z.val.1 - z.val.2, (Submodule.Quotient.mk_eq_zero (Q D)).mp z.property⟩, z.val.2)
  left_inv p := Prod.ext (Subtype.ext (add_sub_cancel_right p.1.val p.2)) rfl
  right_inv z := Subtype.ext (Prod.ext (sub_add_cancel z.val.1 z.val.2) rfl)
  map_add' a b := Subtype.ext (Prod.ext (map_add (restrict D) a b) rfl)
  map_smul' r a := Subtype.ext (Prod.ext (map_smul (restrict D) r a) rfl)

theorem pullbackEquiv_apply (p : X D) : (pullbackEquiv D p).val = (restrict D p, p.2) := rfl

theorem span_eq_ker : (datum D).rootSpan ℤ = LinearMap.ker (LinearMap.snd ℤ (Q D) D.X) := by
  rw [← (base D).span_root_support]
  change span ℤ ((datum D).root '' D.base.support) = _
  rw [span_simple]
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    rfl
  · intro hp
    exact ⟨p.1, Prod.ext rfl (show p.2 = 0 from hp).symm⟩

/-- The character group of the new centre is the original full character lattice. -/
def centreEquiv : (X D ⧸ (datum D).rootSpan ℤ) ≃ₗ[ℤ] D.X :=
  (Submodule.quotEquivOfEq _ _ (span_eq_ker D)).trans
    ((LinearMap.snd ℤ (Q D) D.X).quotKerEquivOfSurjective (fun x => ⟨(0,x), rfl⟩))

instance saturated : Module.IsTorsionFree ℤ ((auxiliary D).X ⧸ (auxiliary D).datum.rootSpan ℤ) :=
  (centreEquiv D).injective.moduleIsTorsionFree _ (map_smul (centreEquiv D))

end Langlands.Endoscopy.ConnectedCentreDatum
