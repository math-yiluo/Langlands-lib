import Langlands.Representation.RealReductive.Vogan.RealParabolicCoinductionExact
import Langlands.Representation.RealReductive.Vogan.CochainNullHomotopy

/-! # Subquotients under real parabolic coinduction -/
set_option autoImplicit false
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Algebra
noncomputable section

namespace Langlands.Archimedean.HarishChandraPair.ModuleRep
universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}

/-- A quotient of a pair submodule, expressed by two intertwiners. -/
def OccursAsSubquotient (I Y : ModuleRep.{u,v,w} P) : Prop :=
  ∃ (Z : ModuleRep.{u,v,w} P) (j : Z.Space →ₗ[ℂ] Y.Space) (q : Z.Space →ₗ[ℂ] I.Space),
    Z.Intertwines Y j ∧ Function.Injective j ∧ Z.Intertwines I q ∧ Function.Surjective q

theorem occursAsSubquotient_of_kernel {X Y I : ModuleRep.{u,v,w} P}
    {f : X.Space →ₗ[ℂ] Y.Space} {g : X.Space →ₗ[ℂ] I.Space}
    (hf : X.Intertwines Y f) (hg : X.Intertwines I g) (hs : Function.Surjective g)
    (hKer : f.ker ≤ g.ker) : I.OccursAsSubquotient Y := by
  let Z := rangeModule hf
  let r : Z.Space →ₗ[ℂ] I.Space := (f.ker.liftQ g hKer).comp f.quotKerEquivRange.symm.toLinearMap
  have hr (x : X.Space) : r (f.rangeRestrict x) = g x := by
    change (f.ker.liftQ g hKer) (f.quotKerEquivRange.symm ⟨f x, _⟩) = g x
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hrInt : Z.Intertwines I r := by
    constructor
    · intro k z
      obtain ⟨x, hx⟩ := z.property
      have hZ : z = f.rangeRestrict x := Subtype.ext hx.symm
      have hk : Z.groupAction k (f.rangeRestrict x) = f.rangeRestrict (X.groupAction k x) :=
        Subtype.ext (hf.1 k x).symm
      change r (Z.groupAction k z) = I.groupAction k (r z)
      rw [hZ, hk, hr, hr]
      exact hg.1 k x
    · intro a z
      obtain ⟨x, hx⟩ := z.property
      have hZ : z = f.rangeRestrict x := Subtype.ext hx.symm
      have ha : Z.lieAction a (f.rangeRestrict x) = f.rangeRestrict (X.lieAction a x) :=
        Subtype.ext (hf.2 a x).symm
      change r (Z.lieAction a z) = I.lieAction a (r z)
      rw [hZ, ha, hr, hr]
      exact hg.2 a x
  have hSub : Z.Intertwines Y f.range.subtype := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨Z, _, r, hSub, Subtype.val_injective, hrInt, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨f.rangeRestrict x, hr x⟩

end Langlands.Archimedean.HarishChandraPair.ModuleRep

namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
open private compactlySplit restrictToCompact from Langlands.Representation.RealReductive.Vogan.RealParabolicCoinductionExact
open CompactEnvelopingInduction
universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (W Z : ModuleRep.{v,u,max u w} P.realParabolicPair)
  (V Y : ModuleRep.{v,u,max u w} R.harishChandraPair)
  (c : V.Space →ₗ[ℂ] W.Space) (d : Y.Space →ₗ[ℂ] Z.Space)

private theorem kernel_le_of_counit
    (hY : ModuleRep.IsRightAdjointValue P.realParabolicPairInclusion Z Y d)
    {T : ModuleRep.{v,u,max u w} R.harishChandraPair}
    {a : T.Space →ₗ[ℂ] V.Space} {b : T.Space →ₗ[ℂ] Y.Space}
    (ha : T.Intertwines V a) (hb : T.Intertwines Y b)
    (h : ∀ x, a x = 0 → d (b x) = 0) : a.ker ≤ b.ker := by
  let M := ModuleRep.kerModule ha
  have hm := hb.comp (ModuleRep.kerModule_inclusion ha)
  obtain ⟨_, _, hu⟩ := hY.2.2.2 M 0 (by intros; simp) (by intros; simp)
  have he : b.comp a.ker.subtype = 0 := by
    refine (hu _ ⟨hm, LinearMap.ext fun x => h x.val (LinearMap.mem_ker.mp x.prop)⟩).trans ?_
    exact (hu 0 ⟨ModuleRep.intertwines_zero M Y, by simp⟩).symm
  exact fun x hx => LinearMap.mem_ker.mpr (LinearMap.congr_fun he ⟨x,hx⟩)

/-- Coinduced values preserve a subquotient relation on their two coefficients. -/
def RealParabolicCoinductionSubquotientStatement : Prop :=
  ModuleRep.IsRightAdjointValue P.realParabolicPairInclusion W V c →
  ModuleRep.IsRightAdjointValue P.realParabolicPairInclusion Z Y d →
  Z.OccursAsSubquotient W → Y.OccursAsSubquotient V

set_option maxHeartbeats 3200000 in
theorem realParabolicCoinductionSubquotient :
    P.RealParabolicCoinductionSubquotientStatement W Z V Y c d := by
  rintro hV hY ⟨U, i, q, hi, hinj, hq, hsurj⟩
  let E := restrictToCompact Y
  obtain ⟨s, hsK, hs⟩ := compactlySplit P (X := U) (Y := Z) q hsurj hq.1
  have hdK (k : P.zeroLevi.maximalCompact) (x : E.Space) :
      d (E.groupAction (P.zeroLeviCompactMap k) x) = Z.groupAction k (d x) := hY.2.1 k x
  have ht (k : P.zeroLevi.maximalCompact) (x : E.Space) :
      (s.comp d) (E.groupAction (P.zeroLeviCompactMap k) x) = U.groupAction k ((s.comp d) x) := by
    rw [LinearMap.comp_apply, hdK, hsK, LinearMap.comp_apply]
  let T : ModuleRep.{v, u, max u w} R.harishChandraPair :=
    { Space := Space E
      groupAction := groupAction E
      lieAction := CompactEnvelopingInduction.lieAction E
      isGKModule := compactEnvelopingInductionCompatible R E }
  let gen := InducedAlgebraModule.generator (compactInclusion R) (coefficientAction E)
  have hGenK (k : R.maximalCompact) (x : E.Space) :
      T.groupAction k (gen x) = gen (E.groupAction k x) := by
    change groupAction E k (tensor E 1 x) = tensor E 1 (E.groupAction k x)
    rw [groupAction_tensor, map_one]
  have hGenL (Z : R.kAlgebra) (x : E.Space) :
      T.lieAction (Z : R.complexLieAlgebra) (gen x) = gen (E.lieAction Z x) := by
    change CompactEnvelopingInduction.lieAction E (Z : R.complexLieAlgebra) (tensor E 1 x) =
      tensor E 1 (E.lieAction Z x)
    rw [lieAction_tensor, mul_one, ← one_mul (UniversalEnvelopingAlgebra.ι ℂ (Z : R.complexLieAlgebra)),
      CompactEnvelopingInduction.balance]
  obtain ⟨f, hf, _⟩ := P.realParabolicCompactExtension E U (s.comp d) ht
  have hfK (k : P.zeroLevi.maximalCompact) (x : T.Space) :
      f (T.groupAction (P.zeroLeviCompactMap k) x) = U.groupAction k (f x) := hf.1 k x
  have hfL (X : P.complexParabolicLie) (x : T.Space) :
      f (T.lieAction X.val x) = U.lieAction X (f x) := hf.2.1 X x
  obtain ⟨a, ⟨ha, hca⟩, _⟩ := hV.2.2.2 T (i.comp f)
    (fun k x => (congrArg i (hfK k x)).trans (hi.1 k _))
    (fun X x => (congrArg i (hfL X x)).trans (hi.2 X _))
  obtain ⟨b, ⟨hb, hdb⟩, _⟩ := hY.2.2.2 T (q.comp f)
    (fun k x => (congrArg q (hfK k x)).trans (hq.1 k _))
    (fun X x => (congrArg q (hfL X x)).trans (hq.2 X _))
  have hker : a.ker ≤ b.ker := by
    apply P.kernel_le_of_counit Z V Y d hY ha hb
    intro x hx
    have hfx : f x = 0 := by
      apply hinj
      change (i.comp f) x = _
      rw [← hca, LinearMap.comp_apply, hx, map_zero, map_zero]
    change (d.comp b) x = _
    rw [hdb, LinearMap.comp_apply, hfx, map_zero]
  apply ModuleRep.occursAsSubquotient_of_kernel ha hb _ hker
  have hbg : E.IntertwinesAlong Y (MonoidHom.id _) R.kAlgebra.incl (b.comp gen) := by
    constructor
    · intro k x
      change b (gen (E.groupAction k x)) = Y.groupAction k (b (gen x))
      rw [← hGenK]
      exact hb.1 k (gen x)
    · intro X x
      change b (gen (E.lieAction X x)) = Y.lieAction X.val (b (gen x))
      rw [← hGenL]
      exact hb.2 X.val (gen x)
  have hdbg : d.comp (b.comp gen) = d := by
    rw [← LinearMap.comp_assoc, hdb, LinearMap.comp_assoc, hf.2.2, ← LinearMap.comp_assoc, hs,
      LinearMap.id_comp]
  obtain ⟨_, _, hu⟩ := P.realParabolicCoinductionCompact Z Y d E hY d hdK
  have he : b.comp gen = LinearMap.id := (hu _ ⟨hbg,hdbg⟩).trans
    (hu LinearMap.id ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩).symm
  exact fun y => ⟨gen y, LinearMap.congr_fun he y⟩

#check RealParabolicCoinductionSubquotientStatement
end Langlands.RealReductive.ParabolicPair
