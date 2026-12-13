import Langlands.Representation.RealReductive.Vogan.RealParabolicCoinductionCompact
import Langlands.Representation.RealReductive.Vogan.CoinductionKernels
import Langlands.Representation.KFiniteDual

/-!
# Exactness of witnessed real parabolic coinduction

The compact correspondence and compact semisimplicity lift cycles
through the preceding differential in the real parabolic comparison.
-/

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped MonoidAlgebra

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private def compactPairInclusion : R.compactPair.RelativePairHom R.harishChandraPair where
  groupHom := MonoidHom.id _
  lieHom := R.kAlgebra.incl
  map_kAlgebra X _ := X.prop
  map_ad _ _ := rfl

private abbrev restrictToCompact (Y : ModuleRep.{v, u, max u w} R.harishChandraPair) :
    ModuleRep.{v, u, max u w} R.compactPair :=
  Y.restrictAlong (compactPairInclusion (R := R)) ⟨continuous_id, fun _ _ h => h⟩

private theorem compactlySplit {X Y : ModuleRep.{v, u, max u w} P.realParabolicPair}
    (q : X.Space →ₗ[ℂ] Y.Space) (hq : Function.Surjective q)
    (hK : ∀ k x, q (X.groupAction k x) = Y.groupAction k (q x)) :
    ∃ s : Y.Space →ₗ[ℂ] X.Space,
      (∀ k y, s (Y.groupAction k y) = X.groupAction k (s y)) ∧ q.comp s = LinearMap.id := by
  let qK := q.intertwiningMap_of_isIntertwiningMap X.groupAction Y.groupAction hK
  let q' := Representation.IntertwiningMap.equivLinearMapAsModule _ _ qK
  let : IsSemisimpleModule ℂ[P.zeroLevi.maximalCompact] X.groupAction.asModule :=
    Langlands.KFiniteDual.isSemisimpleModule X.isGKModule.1 X.isGKModule.2.1
  obtain ⟨s', hs'⟩ := IsSemisimpleModule.lifting_property q'
    (show Function.Surjective q' from hq) LinearMap.id
  let s := (Representation.IntertwiningMap.equivLinearMapAsModule Y.groupAction X.groupAction).symm s'
  exact ⟨s.toLinearMap, fun k y => LinearMap.congr_fun (s.isIntertwining' k) y,
    LinearMap.ext fun y => LinearMap.congr_fun hs' y⟩

variable (I : ModuleCochainComplex.{v, u, max u w} P.realParabolicPair)
  (J : ModuleCochainComplex.{v, u, max u w} R.harishChandraPair)

/-- Every witnessed termwise right adjoint complex for a real parabolic
is exact in positive degrees if the coefficient complex is exact there. -/
def RealParabolicCoinductionExactStatement : Prop :=
  I.IsRightAdjointComplex P.realParabolicPairInclusion J →
  (∀ n, LinearMap.range (I.d n) = LinearMap.ker (I.d (n + 1))) →
  ∀ n, LinearMap.range (J.d n) = LinearMap.ker (J.d (n + 1))

set_option maxHeartbeats 3200000 in
theorem realParabolicCoinductionExact : P.RealParabolicCoinductionExactStatement I J := by
  rintro ⟨c, hc, hcd⟩ hI n
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (J.d_comp_d n) x)
  · let D := ModuleRep.kerModule (I.d_intertwines (n + 1))
    let C := ModuleRep.kerModule (J.d_intertwines (n + 1))
    let E := restrictToCompact C
    let m : E.Space →ₗ[ℂ] (J.term (n + 1)).Space := (LinearMap.ker (J.d (n + 1))).subtype
    have hm : E.IntertwinesAlong (J.term (n + 1)) (MonoidHom.id _) R.kAlgebra.incl m :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    let f := (c (n + 1)).comp m
    have hf (k : P.zeroLevi.maximalCompact) (x : E.Space) :
        f (E.groupAction (P.zeroLeviCompactMap k) x) = (I.term (n + 1)).groupAction k (f x) := by
      change c (n + 1) ((J.term (n + 1)).groupAction (P.zeroLeviCompactMap k) (m x)) = _
      exact (hc (n + 1)).2.1 k (m x)
    have hRange (x : E.Space) : f x ∈ LinearMap.ker (I.d (n + 1)) := by
      have h := LinearMap.congr_fun (hcd (n + 1)) (m x)
      change c (n + 1 + 1) (J.d (n + 1) (m x)) = I.d (n + 1) (f x) at h
      rw [show J.d (n + 1) (m x) = 0 from LinearMap.mem_ker.mp x.prop, map_zero] at h
      exact LinearMap.mem_ker.mpr h.symm
    let fD : E.Space →ₗ[ℂ] D.Space := f.codRestrict _ hRange
    let q : (I.term n).Space →ₗ[ℂ] D.Space := (I.d n).codRestrict _ fun x =>
      LinearMap.mem_ker.mpr (LinearMap.congr_fun (I.d_comp_d n) x)
    have hq : Function.Surjective q := by
      intro y
      have hy : y.val ∈ LinearMap.range (I.d n) := (hI n).symm ▸ y.prop
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩
    have hqK (k : P.zeroLevi.maximalCompact) (x : (I.term n).Space) :
        q ((I.term n).groupAction k x) = D.groupAction k (q x) :=
      Subtype.ext ((I.d_intertwines n).1 k x)
    obtain ⟨s, hsK, hs⟩ := P.compactlySplit q hq hqK
    let f₀ := s.comp fD
    have hf₀ (k : P.zeroLevi.maximalCompact) (x : E.Space) :
        f₀ (E.groupAction (P.zeroLeviCompactMap k) x) = (I.term n).groupAction k (f₀ x) := by
      change s (fD (E.groupAction (P.zeroLeviCompactMap k) x)) = (I.term n).groupAction k (s (fD x))
      rw [show fD (E.groupAction (P.zeroLeviCompactMap k) x) = D.groupAction k (fD x)
        from Subtype.ext (hf k x), hsK]
    obtain ⟨g, hg, _⟩ := P.realParabolicCoinductionCompact (I.term n) (J.term n) (c n) E
      (hc n) f₀ hf₀
    obtain ⟨r, _, hUnique⟩ := P.realParabolicCoinductionCompact (I.term (n + 1)) (J.term (n + 1))
      (c (n + 1)) E (hc (n + 1)) f hf
    have ht : E.IntertwinesAlong (J.term (n + 1)) (MonoidHom.id _) R.kAlgebra.incl
        ((J.d n).comp g) := by
      constructor
      · intro k x
        change J.d n (g (E.groupAction k x)) = (J.term (n + 1)).groupAction k (J.d n (g x))
        rw [show g (E.groupAction k x) = (J.term n).groupAction k (g x) from hg.1.1 k x]
        exact (J.d_intertwines n).1 k (g x)
      · intro Z x
        change J.d n (g (E.lieAction Z x)) =
          (J.term (n + 1)).lieAction (Z : R.complexLieAlgebra) (J.d n (g x))
        rw [show g (E.lieAction Z x) = (J.term n).lieAction (Z : R.complexLieAlgebra) (g x)
          from hg.1.2 Z x]
        exact (J.d_intertwines n).2 Z (g x)
    have hcg : (c (n + 1)).comp ((J.d n).comp g) = f := by
      rw [← LinearMap.comp_assoc, hcd n, LinearMap.comp_assoc, hg.2]
      apply LinearMap.ext
      intro x
      exact congrArg Subtype.val (LinearMap.congr_fun hs (fD x))
    have he : (J.d n).comp g = m :=
      (hUnique _ ⟨ht, hcg⟩).trans (hUnique m ⟨hm, rfl⟩).symm
    intro y hy
    let x : E.Space := ⟨y, hy⟩
    exact ⟨g x, LinearMap.congr_fun he x⟩

#check RealParabolicCoinductionExactStatement

end Langlands.RealReductive.ParabolicPair
