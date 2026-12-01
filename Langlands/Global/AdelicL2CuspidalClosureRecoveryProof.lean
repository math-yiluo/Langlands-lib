import Langlands.Global.AdelicL2CuspidalClosureRecoveryStatement
import Langlands.Global.AdelicL2CuspidalJointAdmissibilityProof
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.FiniteAdelicGroupCompactOpen
import Langlands.Representation.Archimedean.CompactFiniteClosureRecoveryProof

/-! # Proof of closure recovery for stable modules of finite cuspidal vectors -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Global

open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- Closure recovery for a module `M` of canonical finite vectors, stable under `K_∞` and
`G(𝔸_f)`, under an explicit finite-dimensionality hypothesis on the tuples of vectors of `M`
with a common open level and a prescribed `K_∞`-matrix action. Fix the level of a finite vector
of the closure inside the chosen compact open subgroup of `G(𝔸_f)` and apply abstract closure
recovery to the commuting actions of `K_∞` and of this compact level. -/
theorem canonicalL2ClosureRecovery_of_tupleBound (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsMaximalCompactSubgroup F G K)
    (M : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)))
    (hMfin : M ≤ canonicalL2FiniteSubmodule hG K)
    (hMK : ∀ k : K.comap (ofInfinite F G).toMonoidHom, ∀ x ∈ M,
      canonicalL2BoundedRightAction hG (ofInfinite F G k.val) x ∈ M)
    (hMf : ∀ l : FiniteAdelicGroupPoints F G, ∀ x ∈ M,
      canonicalL2BoundedRightAction hG (ofFinite F G l) x ∈ M)
    (hbound : ∀ (L : Subgroup (FiniteAdelicGroupPoints F G)),
      IsOpen (L : Set (FiniteAdelicGroupPoints F G)) →
      ∀ (m : ℕ) (τ : K.comap (ofInfinite F G).toMonoidHom →* Matrix (Fin m) (Fin m) ℂ),
        Continuous τ →
        ∃ A : Submodule ℂ (Fin m → Lp ℂ 2 (canonicalMeasure F G)), FiniteDimensional ℂ A ∧
          ∀ y : Fin m → Lp ℂ 2 (canonicalMeasure F G), (∀ i, y i ∈ M) →
            (∀ l ∈ L, ∀ i, canonicalL2BoundedRightAction hG (ofFinite F G l) (y i) = y i) →
            (∀ (k : K.comap (ofInfinite F G).toMonoidHom) (i : Fin m),
              canonicalL2BoundedRightAction hG (ofInfinite F G k.val) (y i) =
                ∑ j, τ k j i • y j) → y ∈ A) :
    M.topologicalClosure ⊓ canonicalL2FiniteSubmodule hG K = M := by
  classical
  let R := canonicalL2BoundedRightAction hG
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  refine le_antisymm (fun x hx => ?_) (le_inf M.le_topologicalClosure hMfin)
  obtain ⟨hxcl, hxfin⟩ := hx
  obtain ⟨hxK, L, hLo, hLfix⟩ := (mem_canonicalL2FiniteSubmodule hG K x).mp hxfin
  let B := FiniteAdelicGroupPoints F G
  let H := Lp ℂ 2 (canonicalMeasure F G)
  let C := FiniteAdelicGroupPoints.compactOpenSubgroup F G
  let U0 : Subgroup B := L ⊓ C.toSubgroup
  have hU0open : IsOpen (U0 : Set B) := hLo.inter C.isOpen
  have hU0closed : IsClosed (U0 : Set B) := Subgroup.isClosed_of_isOpen U0 hU0open
  have hU0cpt : IsCompact (U0 : Set B) :=
    (FiniteAdelicGroupPoints.isCompact_compactOpenSubgroup F G).of_isClosed_subset hU0closed
      (fun _ h => h.2)
  have _ : CompactSpace U0 := isCompact_iff_compactSpace.mp hU0cpt
  have _ : CompactSpace Kinf :=
    isCompact_iff_compactSpace.mp hK.isMaximalCompact_comap_ofInfinite.1
  have _ : SecondCountableTopology (InfiniteAdelicGroupPoints F G) :=
    InfiniteAdelicGroupPoints.secondCountableTopology F G
  have _ : SecondCountableTopology Kinf := TopologicalSpace.Subtype.secondCountableTopology _
  have _ : SecondCountableTopology U0 := TopologicalSpace.Subtype.secondCountableTopology _
  let π : Kinf →* (H →L[ℂ] H) := R.comp ((ofInfinite F G).toMonoidHom.comp Kinf.subtype)
  let ρ : U0 →* (H →L[ℂ] H) := R.comp ((ofFinite F G).toMonoidHom.comp U0.subtype)
  have hrep : Langlands.Archimedean.linearRepresentation π =
      ((canonicalL2RightAction F G centralSplitTorusCharacter hG).comp
        (ofInfinite F G).toMonoidHom).comp Kinf.subtype := by
    ext k v
    rfl
  have hfinite (m : H) (hm : m ∈ canonicalL2FiniteSubmodule hG K) :
      FiniteVectors.IsFiniteVector (Langlands.Archimedean.linearRepresentation π) m := by
    rw [hrep]
    exact hm.1
  have hπn (k : Kinf) (v : H) : ‖π k v‖ = ‖v‖ := norm_canonicalL2RightAction hG _ v
  have hρn (u : U0) (v : H) : ‖ρ u v‖ = ‖v‖ := norm_canonicalL2RightAction hG _ v
  have hπc (v : H) : Continuous fun k : Kinf => π k v :=
    (continuous_canonicalL2RightAction_orbit hG v).comp
      ((ofInfinite F G).continuous.comp continuous_subtype_val)
  have hρc (v : H) : Continuous fun u : U0 => ρ u v :=
    (continuous_canonicalL2RightAction_orbit hG v).comp
      ((ofFinite F G).continuous.comp continuous_subtype_val)
  have hcomm (k : Kinf) (u : U0) (v : H) : π k (ρ u v) = ρ u (π k v) := by
    change (R (ofInfinite F G k.val) * R (ofFinite F G u.val)) v =
      (R (ofFinite F G u.val) * R (ofInfinite F G k.val)) v
    rw [← map_mul, ← map_mul, (factors_commute F G k.val u.val).eq]
  have hsm (m : H) (hm : m ∈ M) :
      ∃ S : Subgroup U0, IsOpen (S : Set U0) ∧ ∀ s ∈ S, ρ s m = m := by
    obtain ⟨_, Lm, hLmo, hLmfix⟩ := (mem_canonicalL2FiniteSubmodule hG K m).mp (hMfin hm)
    exact ⟨Lm.comap U0.subtype, hLmo.preimage continuous_subtype_val,
      fun s hs => hLmfix s.val hs⟩
  have hadm (m : ℕ) (τ : Kinf →* Matrix (Fin m) (Fin m) ℂ) (hτ : Continuous τ) :
      ∃ A : Submodule ℂ (Fin m → H), FiniteDimensional ℂ A ∧
        ∀ y : Fin m → H, (∀ i, y i ∈ M) → (∀ u i, ρ u (y i) = y i) →
          (∀ k i, π k (y i) = ∑ j, τ k j i • y j) → y ∈ A := by
    obtain ⟨A, hA, hmem⟩ := hbound U0 hU0open m τ hτ
    refine ⟨A, hA, fun y hyM hyU hyK => hmem y hyM ?_ hyK⟩
    intro l hl i
    exact hyU ⟨l, hl⟩ i
  exact Langlands.Archimedean.compactFiniteClosureRecovery.{0, 0, 0} π ρ hπn hπc hρn hρc hcomm M
    (fun k v hv => hMK k v hv) (fun u v hv => hMf u.val v hv)
    (fun m hm => hfinite m (hMfin hm)) hsm hadm x hxcl (fun u => hLfix u.val u.property.1)
    (hfinite x hxfin)

/-- For a module of finite vectors inside an irreducible cuspidal subspace, joint admissibility
supplies the tuple bound of `canonicalL2ClosureRecovery_of_tupleBound`. -/
theorem adelicL2CuspidalClosureRecovery : AdelicL2CuspidalClosureRecoveryStatement := by
  classical
  intro F _ _ G _ _ _ hPD hG K hK N d rho hN hrho hsmooth R Kinf V hV hVc M hMle hMK hMf
  refine canonicalL2ClosureRecovery_of_tupleBound F G hG K hK M (hMle.trans inf_le_right)
    hMK hMf ?_
  intro L hL m τ _
  obtain ⟨A, hA, hmem⟩ := adelicL2CuspidalJointAdmissibility F G hPD hG K hK rho hN hrho
    hsmooth V hV hVc L hL m τ
  exact ⟨A, hA, fun y hyM hyL hyK => (hmem y).mpr ⟨fun i => (hMle (hyM i)).1, hyL, hyK⟩⟩

end Langlands.Global
