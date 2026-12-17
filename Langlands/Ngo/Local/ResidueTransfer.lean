import Langlands.Ngo.Local.EndoscopicPicard
import Langlands.GroupScheme.Loop.PositiveExtension

/-! # Rational form of the local endoscopic comparison -/

noncomputable section

universe u v w z

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Local

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

attribute [local instance] SmoothPicardKernel.pullAffine SmoothPicardKernel.pullSmooth

/-- The Picard sequence over the residue field, the kernel after Weil restriction,
and its decomposition into the kernel groups on the geometric discs. -/
def HasResidueKernel (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    [FiniteDimensional k K] [Algebra.IsSeparable k K]
    {U V : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    [IsCommMonObj U.X] [IsCommMonObj V.X]
    [IsAffineHom U.X.hom] [IsAffineHom V.X.hom] [Smooth U.X.hom] [Smooth V.X.hom]
    (m : U ⟶ V) (r : ℕ) : Prop :=
  HasPicardSequence m r ∧ lieColength m = r ∧
  ∃ (hm : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map m))
    (D : SmoothPicardKernel m),
    topologicalKrullDim (D.residueKernel k).X.left =
      ((Module.finrank k K * r : ℕ) : WithBot ℕ∞) ∧
    (∀ A : CommAlgCat.{u} k, Function.Injective (D.residueIncl k A) ∧
      (D.residueIncl k A).range = (picardMap m ((AffineWeil.tensorFunctor k K).obj A)).ker) ∧
    ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω],
      Nonempty ((baseChange (Spec.algebraMap k Ω)).obj (D.residueKernel k) ≅
        GroupScheme.pi (fun τ : K →ₐ[k] Ω =>
          letI := τ.toAlgebra
          (D.baseExtension Ω hm).group))

variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    [FiniteDimensional k K] [Algebra.IsSeparable k K]
    {U V : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    [IsCommMonObj U.X] [IsCommMonObj V.X]
    [IsAffineHom U.X.hom] [IsAffineHom V.X.hom] [Smooth U.X.hom] [Smooth V.X.hom]
    {m : U ⟶ V} {L : Type u} [Field L] [Algebra K L]

theorem hasResidueKernel_of_extension
    {U' V' : GroupScheme (Spec (CommRingCat.of (PowerSeries L)))}
    [IsAffineHom U'.X.hom] [IsAffineHom V'.X.hom] {n : U' ⟶ V'}
    (d : DiscMapExtension m n)
    (hn : IsIso ((baseChange (Spec.algebraMap (PowerSeries L) (LaurentSeries L))).map n))
    {r : ℕ} (hr : lieColength n = r) : HasResidueKernel k m r := by
  have hm := d.generic_iff.mpr hn
  let D := SmoothPicardKernel.ofGenericIso m hm
  have hd := d.lieColength_eq.trans hr
  exact ⟨D.sequence hm hd, hd, hm, D, D.residue_dim k hd,
    fun A => ⟨D.residueIncl_injective k A, D.residueIncl_exact k A⟩,
    fun Ω _ _ _ => ⟨D.geometricProduct hm k Ω⟩⟩

/-- Local equations of a divisor that agree up to a unit after extending
coefficients have equal orders. -/
theorem order_eq_of_extension {s : PowerSeries K} {t : PowerSeries L}
    (h : Associated (PowerSeries.map (algebraMap K L) s) t) : s.order = t.order := by
  obtain ⟨u, rfl⟩ := h
  rw [PowerSeries.order_mul, PowerSeries.order_zero_of_isUnit u.isUnit, add_zero]
  refine le_antisymm (PowerSeries.le_order_map _) (PowerSeries.le_order _ _ ?_)
  intro i hi
  apply (algebraMap K L).injective
  rw [map_zero, ← PowerSeries.coeff_map]
  exact PowerSeries.coeff_of_lt_order _ hi

variable [IsAlgClosed L] {I : Type v} {J : Type w} [Finite I] [Finite J]
    {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    {G : RootDatum I X Y} {H : RootDatum J X Y} [G.IsReduced] [H.IsReduced] [Finite G.weylGroup]
    (h : IsRootSubdatum G H) {b : G.Base} {c : H.Base} {S : Finset X}
    (a : toralInvariants L H →ₐ[L] PowerSeries L)
    {M : CommGroupScheme (Spec (CommRingCat.of (toralInvariants L G)))}
    {N : CommGroupScheme (Spec (CommRingCat.of (toralInvariants L H)))}
    [IsAffine M.toGrp.X.left] [IsAffine N.toGrp.X.left]
    [Smooth M.toGrp.X.hom] [Smooth N.toGrp.X.hom]
    (e : affinePointFunctor M.toGrp ≅ Cameral.rootFunctor L G)
    (f : affinePointFunctor N.toGrp ≅ Cameral.rootFunctor L H)

/-- Apply the geometric comparison to any rational form of the transfer.
The comparison of divisor equations only requires association on the split disc. -/
theorem hasResidueKernel_of_endoscopicTransfer (p : EndoscopicPicardStatement.{u,v,w,z})
    (hb : GoodCharacteristic L b) (hc : GoodCharacteristic L c) (hs : IsComplementaryHalf G H S)
    (ha : transferArc (Cameral.invariants_le L h) a (rootDiscriminant L G) ≠ 0)
    (d : DiscMapExtension m (endoscopicTransfer h a e f))
    {s : PowerSeries K} (hs' : Associated (PowerSeries.map (algebraMap K L) s)
      (a (endoscopicResultant h (Cameral.invariants_le L h) hs))) :
    HasResidueKernel k m s.order.toNat := by
  obtain ⟨ha₁, ha₂, _, _, ⟨hn, _⟩, hr⟩ := p L I J X Y G H h b c hb hc S hs a ha M N e f
  rw [order_eq_of_extension hs']
  have := isAffineHom_of_isAffine (arcGroup (transferArc (Cameral.invariants_le L h) a) M).toGrp.X.hom
  have := isAffineHom_of_isAffine (arcGroup a N).toGrp.X.hom
  exact hasResidueKernel_of_extension k d hn hr

end Langlands.Ngo.Local

#check Langlands.Ngo.Local.HasResidueKernel
