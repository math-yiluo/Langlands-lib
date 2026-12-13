import Langlands.BaseChange.Unitary.SimilitudeFibrePatches
import Langlands.BaseChange.Unitary.SimilitudeGeometricCentralizers
import Langlands.TraceFormula.SingleOrbitGeometricTrace

/-! # Transporting ordinary and twisted representatives at finite places -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {k : Type} [Field k] [NumberField k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] (v : Langlands.Global.FinitePlace k)
  (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

local notation "Fv" => FiniteCompletion k v
local notation "Gv" => PlaceGroupPoints k G (Sum.inr v)
local notation "liftv" => geometricPointMap (k := k) (F := Fv)
local notation "Pv" => placeCompletion k (Sum.inr v)

/-- The ordinary fibre moves along the regular torus with exponent one. -/
theorem nonempty_similitudeOrdinaryPatchAt {g : Gv} (hg : IsSimilitudeRegularAt i v true g)
    (r : SimilitudeFibreRepresentatives (MonoidHom.id Gv) (SimilitudeStablyConjugate g)) :
    Nonempty (SimilitudeFibrePatch (MonoidHom.id Gv) 1 SimilitudeStablyConjugate
      (IsSimilitudeRegularAt i v true) g r) := by
  have hn (u : Gv) : similitudeOrderedNorm (MonoidHom.id Gv) 1 u = u := by
    rw [similitudeOrderedNorm_succ, similitudeOrderedNorm_zero, one_mul]
    rfl
  refine nonempty_similitudeFibrePatch (liftv G) (liftv G) (geometricPointMap_injective G)
    (fun _ => rfl) ?_ ?_ ?_ hg r
  · rintro x u ⟨c, hc⟩
    rw [hn] at hc
    exact ⟨c, Subgroup.mem_top _, hc⟩
  · intro x hx a b ha hb
    obtain ⟨_, _, _, ht, _⟩ := hx
    exact commute_of_same_torus ht ha hb
  · intro x hx u hu
    rw [hn]
    exact exists_centralizerEquiv_of_similitudeStablyConjugateAt v i hx hu

variable {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L]
  [LocallyOfFiniteType G.X.hom]

local notation "W" => weilGroup k L G
local notation "J" => AffineWeil.unit k L G

set_option maxHeartbeats 800000 in
/-- The twisted fibre moves with exponent equal to the period of the cyclic action. -/
theorem nonempty_similitudeTwistedPatchAt (σ : L ≃ₐ[k] L) (d : ℕ) (hσ : IsCyclicAlgebra σ d)
    {g : Gv} (hg : IsSimilitudeRegularAt i v true g)
    (r : SimilitudeFibreRepresentatives
      (GroupScheme.affinePointsTarget W (unitGaloisAut k L G σ).asIso.hom Pv)
      (IsSimilitudeStableNorm J (unitGaloisAut k L G σ) d g)) :
    Nonempty (SimilitudeFibrePatch
      (GroupScheme.affinePointsTarget W (unitGaloisAut k L G σ).asIso.hom Pv) d
      (IsSimilitudeStableNorm J (unitGaloisAut k L G σ) d)
      (IsSimilitudeRegularAt i v true) g r) := by
  refine nonempty_similitudeFibrePatch ((liftv W).comp (G.affinePointsTarget J Pv))
    (liftv W) (geometricPointMap_injective W) ?_ ?_ ?_ ?_ hg r
  · intro z
    erw [unitGaloisAut_hom, unitGalois_iterate (G := G) σ Pv d z, hσ.pow_eq_one, unitGaloisAction_one,
      affinePointsTarget_identity]
    rfl
  · rintro x u ⟨c, hc⟩
    exact IsTwistedConjugate.symm ⟨c, Subgroup.mem_top _, hc⟩
  · intro x hx a b ha hb
    obtain ⟨_, _, _, ht, _⟩ := hx
    erw [MonoidHom.comp_apply, geometricPointMap_target (F := Fv) J x] at ha hb
    exact commute_geometric_unit_of_torus ht ha hb
  · intro x hx u hu
    exact exists_centralizerEquiv_of_similitudeStableNormAt v i σ d hσ hx hu

end Langlands.BaseChange.Unitary
