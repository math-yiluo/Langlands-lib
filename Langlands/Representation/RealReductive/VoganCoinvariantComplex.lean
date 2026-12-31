import Langlands.Representation.RealReductive.VoganChainHomology
import Langlands.Representation.RealReductive.VoganPairCoinvariants
import Langlands.Representation.RealReductive.VoganProjectiveClass

/-! # Detecting projective classes on the homology of coinvariants -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair.ModuleRep.TestResolution
open ModuleChainComplex
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v t w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {T : ModuleRep.{u,v,t} P} (E : TestResolution T) (U : StableIdeal P)

/-- Take coinvariants of the unaugmented complex underlying a resolution. -/
def coinvariantComplex : ModuleChainComplex.{u,v,t} P where
  term m := U.coinvariants (E.term m)
  d m := (U.map (E.hd m)).val
  hd m := arrows.intertwines (U.map (E.hd m))
  dd m := by
    ext x
    obtain ⟨y,rfl⟩ := U.projection_surjective (E.term (m+1+1)) x
    have h : E.d m (E.d (m+1) y) = 0 := LinearMap.mem_ker.mp
      ((E.exact_succ m).le (LinearMap.mem_range_self _ y))
    rw [LinearMap.comp_apply,U.map_projection,U.map_projection,h,map_zero,LinearMap.zero_apply]

theorem coinvariant_d_projection (m : ℕ) (x : (E.term (m+1)).Space) :
    (E.coinvariantComplex U).d m (U.projection (E.term (m+1)) x) =
      U.projection (E.term m) (E.d m x) := rfl

theorem coinvariant_lifts (hp : ∀ m, IsProjectiveTest.{u,v,t,t} (E.term m)) :
    (E.coinvariantComplex U).LiftsDifferentials :=
  fun m => StableIdeal.lift (hp m) (U.trivial_coinvariants (E.term (m+1)))
    ((E.coinvariantComplex U).hd m)

variable {E U} {n : ℕ} {C : ModuleRep.{u,v,w} P}

theorem preBoundary_of_descend (hc : U.Trivial C) {f : (E.term n).arrows C}
    (hb : (E.coinvariantComplex U).PreBoundary C n (StableIdeal.descend hc f)) :
    E.PreBoundary C n f := by
  cases n with
  | zero =>
    change StableIdeal.descend hc f = 0 at hb
    exact Subtype.ext (LinearMap.ext fun x =>
      LinearMap.congr_fun (congrArg Subtype.val hb) (U.projection (E.term 0) x))
  | succ m =>
    obtain ⟨g,hg⟩ := hb
    refine ⟨(U.projection_intertwines (E.term m)).pre _ g,LinearMap.ext fun x => ?_⟩
    exact LinearMap.congr_fun hg (U.projection (E.term (m+1)) x)

theorem HasNonzeroClassTo.coinvariant (h : E.HasNonzeroClassTo C n) (hc : U.Trivial C) :
    ∃ f : ((E.coinvariantComplex U).term n).arrows C,
      f.val.comp ((E.coinvariantComplex U).d n) = 0 ∧
      ¬ (E.coinvariantComplex U).PreBoundary C n f := by
  obtain ⟨f,hf,hn⟩ := h
  refine ⟨StableIdeal.descend hc f,LinearMap.ext fun x => ?_,
    fun hb => hn (preBoundary_of_descend hc hb)⟩
  obtain ⟨y,rfl⟩ := U.projection_surjective (E.term (n+1)) x
  exact LinearMap.congr_fun hf y

theorem HasNonzeroClassTo.homology (h : E.HasNonzeroClassTo C n) (hc : U.Trivial C)
    (hp : ∀ m, IsProjectiveTest.{u,v,t,t} (E.term m))
    (hz : ∀ m < n, ∃ z : (E.coinvariantComplex U).ChainEnd,
      (∀ f : ((E.coinvariantComplex U).term n).arrows C, f.val.comp (z.op n).val = f.val) ∧
      ∀ x ∈ (E.coinvariantComplex U).cycles m,
        (z.op m).val x ∈ LinearMap.range ((E.coinvariantComplex U).d m)) :
    ∃ g : ((E.coinvariantComplex U).homology n).arrows C, g ≠ 0 := by
  obtain ⟨f,hf,hn⟩ := h.coinvariant hc
  refine ⟨onHomology f hf,onHomology_ne_zero f hf (E.coinvariant_lifts U hp) ?_ hn⟩
  intro m hm
  obtain ⟨z,hz,hb⟩ := hz m hm
  exact ⟨z,hz f,hb⟩

end Langlands.Archimedean.HarishChandraPair.ModuleRep.TestResolution
