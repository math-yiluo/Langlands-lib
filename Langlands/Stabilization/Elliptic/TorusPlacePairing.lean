import Langlands.Stabilization.Elliptic.RealTorusPairing
import Langlands.GaloisCohomology.Global.BrauerSequence.RealComparison

/-! # The local torus pairings in decomposition coordinates -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Elliptic.LocalTorusComparison

open Global GroupScheme Galois Endoscopy Endoscopy.LocalDuality
open TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Finite

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L]
    (T : CommGroupScheme (Spec (CommRingCat.of L)))
local notation "M" => AlgebraicClosure L
local notation "ρ" => torusAction L M T

/-- Put cohomology in the first variable of local duality. -/
def finitePairing (hT : IsTorus T.toGrp) :
    TorusH1 L M T ≃* (Components ρ →* ℂˣ) :=
  have h := (torusDuality L M T hT).1
  have := h.1
  transpose h.2.2.2.exists.choose

theorem finitePairing_spec (hT : IsTorus T.toGrp) (κ : fixedDual ρ)
    (y : TorusH1 L M T) (v : ℂˣ) :
    HasTorusValue L M T κ y v ↔ finitePairing L T hT y (component ρ κ) = v :=
  ((torusDuality L M T hT).1.2.2.2.exists.choose_spec κ y v).symm

theorem finitePairing_natural (U : CommGroupScheme (Spec (CommRingCat.of L))) (f : T ⟶ U)
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (κ : fixedDual ρ) (ξ : fixedDual (torusAction L M U))
    (hp : IsDualPullback L M f κ ξ) (y : TorusH1 L M T) :
    finitePairing L U hU (torusH1Map L M f y) (component _ ξ) =
      finitePairing L T hT y (component _ κ) :=
  (torusCupDescent L M T U hT hU f κ ξ hp y _ _
    ((finitePairing_spec L T hT κ y _).mpr rfl)
    ((finitePairing_spec L U hU ξ _ _).mpr rfl)).symm

end Finite

variable (F : Type) [Field F] [NumberField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (v : Places F) (emb : AlgebraicClosure F →ₐ[F] AlgebraicClosure (Completion F v))
    (κ : fixedDual (geometricAction F T))

/-- The restricted character in the geometric coordinates of the local torus. -/
def dualAt (hT : IsTorus T.toGrp) (v : Places F)
    (emb : AlgebraicClosure F →ₐ[F] AlgebraicClosure (Completion F v))
    (κ : fixedDual (geometricAction F T)) : PlaceDual T v :=
  pushFixed (chart F (Completion F v) T emb hT)
    (restrictDual (geometricAction F T) (decompositionMonoidHom (Completion F v) emb) κ)

theorem isDualImage_iff (χ : PlaceDual T v) :
    IsDualImage T v emb κ χ ↔ χ = dualAt F T hT v emb κ := by
  have hd : IsDualImage T v emb κ (dualAt F T hT v emb κ) := fun x =>
    pushFixed_apply (chart F (Completion F v) T emb hT)
      (restrictDual (geometricAction F T) (decompositionMonoidHom (Completion F v) emb) κ) x
  refine ⟨fun h => ?_, fun he => he.symm ▸ hd⟩
  apply Subtype.ext
  apply MonoidHom.ext
  intro y
  obtain ⟨x, hx⟩ := (chart F (Completion F v) T emb hT).surjective y.toAdd
  change χ.val (ofAdd y.toAdd) = (dualAt F T hT v emb κ).val (ofAdd y.toAdd)
  rw [← hx]
  exact (h x).trans (hd x).symm

theorem pairsAt_iff (i : Embeddings F) (y : PlaceH1 T v) (d : ℂˣ) :
    PairsAt T i κ v y d ↔ HasPlaceValue T v (dualAt F T hT v (i v) κ) y d := by
  constructor
  · rintro ⟨χ, hχ, h⟩
    rw [(isDualImage_iff F T hT v (i v) κ χ).mp hχ] at h
    exact h
  exact fun h => ⟨_, (isDualImage_iff F T hT v (i v) κ _).mpr rfl, h⟩

/-- The same embeddings as those used in `finiteDecomposition` and `realDecomposition`. -/
def standardEmbeddings : Embeddings F
  | .inl w => (PlaceEmbeddings.standard F).infinite w
  | .inr u => (PlaceEmbeddings.standard F).finite u

local instance finiteVal (u : FinitePlace F) : ValuativeRel (FiniteCompletion F u) :=
  FiniteCompletion.valuativeRel u
local instance finiteLocal (u : FinitePlace F) : IsNonarchimedeanLocalField (FiniteCompletion F u) :=
  FiniteCompletion.isNonarchimedeanLocalField u
local instance finiteChar (u : FinitePlace F) : CharZero (FiniteCompletion F u) :=
  charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F u)).injective

/-- The natural pairing at a finite place, including the transfer-factor value formula. -/
theorem finite_family (u : FinitePlace F) :
    ∃ e : ∀ S : CommGroupScheme (Spec (CommRingCat.of F)),
      LocalTorusH1 F (FiniteCompletion F u) S →* (LocalComponents F S (finiteDecomposition F u) →* ℂˣ),
      IsNaturalLocalPairing F (FiniteCompletion F u) ((PlaceEmbeddings.standard F).finite u) e ∧
      ∀ S : CommGroupScheme (Spec (CommRingCat.of F)), IsTorus S.toGrp → Function.Bijective (e S) ∧
        ∀ (κ : fixedDual (geometricAction F S)) (y : LocalTorusH1 F (FiniteCompletion F u) S) (d : ℂˣ),
          PairsAt S (standardEmbeddings F) κ (.inr u) (classEquiv F (FiniteCompletion F u) S y) d ↔
            e S y (localComponent F S (finiteDecomposition F u) κ) = d := by
  let L := FiniteCompletion F u
  obtain ⟨e, he, heq⟩ := transport_family F L ((PlaceEmbeddings.standard F).finite u)
    (finitePairing L) (finitePairing_natural L)
  refine ⟨e, he, fun S hS => ?_⟩
  rw [heq S hS]
  refine ⟨MulEquiv.bijective _, ?_⟩
  intro κ y d
  rw [pairsAt_iff F S hS]
  exact finitePairing_spec L _ (local_isTorus F L S hS)
    (dualAt F S hS (.inr u) (standardEmbeddings F _) κ) (classEquiv F L S y) d

set_option maxHeartbeats 3000000 in
/-- The natural pairing at a real place, including the sign representative formula. -/
theorem real_family (w : {w : NumberField.InfinitePlace F // w.IsReal}) :
    ∃ e : ∀ S : CommGroupScheme (Spec (CommRingCat.of F)),
      LocalTorusH1 F w.1.Completion S →* (LocalComponents F S (realDecomposition F w) →* ℂˣ),
      IsNaturalLocalPairing F w.1.Completion ((PlaceEmbeddings.standard F).infinite w.1) e ∧
      ∀ S : CommGroupScheme (Spec (CommRingCat.of F)), IsTorus S.toGrp → Function.Bijective (e S) ∧
        ∀ (κ : fixedDual (geometricAction F S)) (y : LocalTorusH1 F w.1.Completion S) (d : ℂˣ),
          PairsAt S (standardEmbeddings F) κ (.inl w.1) (classEquiv F w.1.Completion S y) d ↔
            e S y (localComponent F S (realDecomposition F w) κ) = d := by
  let L := w.1.Completion
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let r : L ≃+* ℝ := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal w.2
  obtain ⟨e, he, heq⟩ := transport_family F L ((PlaceEmbeddings.standard F).infinite w.1)
    (fun S => RealSign.pairing L S r) (fun S => RealSign.pairing_natural L S r)
  refine ⟨e, he, fun S hS => ?_⟩
  rw [heq S hS]
  refine ⟨MulEquiv.bijective _, ?_⟩
  intro κ y d
  rw [pairsAt_iff F S hS]
  exact RealSign.pairing_spec L _ r (local_isTorus F L S hS)
    (dualAt F S hS (.inl w.1) (standardEmbeddings F _) κ) (classEquiv F L S y) d

include hT in
/-- At a complex place the norm on cocharacters is the identity and the value is one. -/
theorem complex_value (w : NumberField.InfinitePlace F) (hw : ¬w.IsReal)
    (i : Embeddings F) (d : ℂˣ) :
    PairsAt T i κ (.inl w) 1 d ↔ d = 1 := by
  have hσ := GaloisCohomology.eq_one_of_isComplex w
    (NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw)
  have : Subsingleton Gal(AlgebraicClosure w.Completion/w.Completion) :=
    ⟨fun σ τ => (hσ σ).trans (hσ τ).symm⟩
  rw [pairsAt_iff F T hT]
  change HasInfiniteTorusValue w.Completion _ _ _ _ ↔ _
  constructor
  · rintro ⟨j, x, hx, hv, _⟩
    rw [Finset.sum_eq_single 1, map_one, Module.End.one_apply] at hx
    · rw [hx, ofAdd_zero, map_one] at hv
      exact hv.symm
    · exact fun σ _ hn => (hn (hσ σ)).elim
    · simp
  rintro rfl
  refine ⟨Fintype.ofFinite _, 0, by simp, by rw [ofAdd_zero, map_one],
    ⟨1, fun σ τ => by simp⟩, IsLocallyConstant.one, rfl, ?_⟩
  intro σ
  rw [ite_eq_left (hσ σ)]
  rfl

end Langlands.Stabilization.Elliptic.LocalTorusComparison
