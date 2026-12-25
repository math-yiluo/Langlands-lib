import Langlands.Stabilization.Descent.TamagawaTriangle

/-! # Exactness on continuous cocycles of adelic classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open TwistedElliptic Adelic Tamagawa

universe u

namespace Tamagawa

private theorem ker_iff_boundary {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {D E : CoeffComplex Γ} (f : D.Map E) (x : D.cycles) :
    D.classOf x ∈ f.onH0.ker ↔ ∃ y, E.boundary y = f.triples x.val :=
  QuotientGroup.eq_one_iff (f.cycles x)

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} (R : TorusResolution i)

private theorem stable_to_ker (hv : VanishesTwo R.shiftedStable.classes) :
    R.shiftedInclusion.onH0.range ≤ (toCover R).onH0.ker := by
  rintro _ ⟨z,rfl⟩
  induction z using QuotientGroup.induction_on with
  | _ x =>
    obtain ⟨u,hu⟩ := hv x.val.1 x.property.1 x.property.2.2.1
    let f := R.shiftedInclusion
    apply (ker_iff_boundary (toCover R) (f.cycles x)).mpr
    refine ⟨(u.map f.a, x.val.2.2), Prod.ext ?_ (Prod.ext ?_ rfl)⟩
    · funext ⟨σ,τ⟩
      change R.shiftedAmbient.α σ (f.a (u τ)) * f.a (u σ) / f.a (u (σ * τ)) =
        f.a (x.val.1 (σ,τ))
      rw [← hu, map_div, map_mul f.a, f.actA]
    · funext σ
      have hz (a : R.shiftedStable.classes.A) :
          R.shiftedStable.classes.g (R.shiftedAmbient.f (f.a a)) = 1 := by
        rw [← f.squareF]
        exact R.shiftedStable.classes.complex _
      change R.shiftedStable.classes.g (R.shiftedAmbient.f (f.a (u σ))) *
        R.shiftedStable.classes.γ σ x.val.2.2 /
        x.val.2.2 = R.shiftedStable.classes.g (x.val.2.1 σ)
      rw [hz, one_mul, x.property.2.2.2.2, mul_div_cancel_right]

private theorem ker_to_stable (hd : R.shiftedAmbient.DiscreteAction) :
    (toCover R).onH0.ker ≤ R.shiftedInclusion.onH0.range := by
  intro z
  induction z using QuotientGroup.induction_on with
  | _ x =>
    intro hx
    obtain ⟨⟨u,w⟩,h⟩ := (ker_iff_boundary (toCover R) x).mp hx
    let t := R.shiftedAmbient.toCycles hd (u,1)
    let y := x / t
    have ha : y.val.1 = 1 := by
      have hh : t.val.1 = x.val.1 := by
        have he := congrArg Prod.fst h
        exact he
      change x.val.1 / t.val.1 = 1
      rw [hh, div_self']
    have hb (σ : Gal F) : y.val.2.1 σ = x.val.2.1 σ / R.shiftedAmbient.f (u σ) := by
      change x.val.2.1 σ /
        (R.shiftedAmbient.f (u σ) * R.shiftedAmbient.β σ 1 / 1) = _
      rw [map_one, mul_one, div_one]
    have hy : R.shiftedStable.classes.IsCycle (1, y.val.2.1, w) := by
      refine ⟨IsLocallyConstant.one, y.property.2.1, ?_, ?_, ?_⟩
      · intros; simp
      · intro σ τ
        have he := y.property.2.2.2.1 σ τ
        rw [ha, Pi.one_apply, map_one] at he
        simp only [Pi.one_apply, map_one]
        exact he
      · intro σ
        let v : R.shiftedStable.classes.C := w
        have hw : R.shiftedStable.classes.g (R.shiftedAmbient.f (u σ)) *
            R.shiftedStable.classes.γ σ v / v = R.shiftedStable.classes.g (x.val.2.1 σ) := by
          have he := congrArg (fun p => p.2.1 σ) h
          exact he
        change R.shiftedStable.classes.γ σ v = R.shiftedStable.classes.g (y.val.2.1 σ) * v
        rw [hb]
        erw [map_div R.shiftedStable.classes.g, ← hw]
        rw [div_right_comm, mul_div_cancel_left, div_mul_cancel]
    let s : R.shiftedStable.classes.cycles := ⟨_,hy⟩
    have hs : R.shiftedInclusion.cycles s = y := by
      apply Subtype.ext
      refine Prod.ext ?_ (Prod.ext rfl rfl)
      change (fun _ => R.shiftedInclusion.a 1) = y.val.1
      rw [ha]; funext; exact map_one _
    refine ⟨R.shiftedStable.classes.classOf s, ?_⟩
    change R.shiftedAmbient.classOf (R.shiftedInclusion.cycles s) = R.shiftedAmbient.classOf x
    have ht : R.shiftedAmbient.classOf t = 1 := (QuotientGroup.eq_one_iff t).mpr ⟨(u,1),rfl⟩
    rw [hs, show y = x / t from rfl, map_div, ht, div_one]

private theorem cover_exact :
    (toCover R).onH0.range = (toTorus R).onH0.ker := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    induction z using QuotientGroup.induction_on with
    | _ x =>
      apply (ker_iff_boundary (toTorus R) ((toCover R).cycles x)).mpr
      refine ⟨(⟨x.val.2.1,x.property.2.1⟩,1), Prod.ext ?_ (Prod.ext ?_ rfl)⟩
      · funext ⟨σ,τ⟩
        exact div_eq_iff_eq_mul.mpr (x.property.2.2.2.1 σ τ)
      · funext σ
        change (torusPair R).f (x.val.2.1 σ) * (torusPair R).β σ 1 / 1 =
          (torusPair R).f (x.val.2.1 σ)
        rw [map_one, mul_one, div_one]
  · intro z
    induction z using QuotientGroup.induction_on with
    | _ x =>
      intro hx
      obtain ⟨⟨u,w⟩,h⟩ := (ker_iff_boundary (toTorus R) x).mp hx
      have hy : R.shiftedAmbient.IsCycle (x.val.1, u, 1) := by
        refine ⟨x.property.1,u.isLocallyConstant,x.property.2.2.1,?_,fun _ => rfl⟩
        intro σ τ
        have he := congrArg (fun p => p.1 (σ,τ)) h
        exact div_eq_iff_eq_mul.mp he
      let y : R.shiftedAmbient.cycles := ⟨_,hy⟩
      refine ⟨R.shiftedAmbient.classOf y, ?_⟩
      apply Eq.symm
      apply (QuotientGroup.eq_iff_div_mem (x := x) (y := (toCover R).cycles y)).mpr
      change ∃ t, (coverPair R).boundary t = x.val / ((toCover R).cycles y).val
      refine ⟨(1,w), Prod.ext ?_ (Prod.ext ?_ rfl)⟩
      · funext ⟨σ,τ⟩
        change (coverPair R).α σ 1 * 1 / 1 = x.val.1 (σ,τ) / x.val.1 (σ,τ)
        rw [map_one, mul_one, div_self', div_self']
      · funext σ
        let v : (coverPair R).B := w
        let a : (coverPair R).B := (torusPair R).f (u σ)
        have hw : a * (coverPair R).β σ v / v = x.val.2.1 σ := by
          have he := congrArg (fun p => p.2.1 σ) h
          exact he
        change (coverPair R).f 1 * (coverPair R).β σ v / v = x.val.2.1 σ / a
        rw [map_one, one_mul, ← hw, div_right_comm, mul_div_cancel_left]

end Tamagawa

/-- The quotient by stable classes maps isomorphically to the kernel on the
covering pair, via the quotient `T → V` on the middle cochain. -/
theorem tamagawaTriangle : TamagawaTriangleStatement := by
  intro F _ _ I G _ _ i R hv hd
  have h₁ := le_antisymm (stable_to_ker R hv) (ker_to_stable R hd)
  have h₂ := cover_exact R
  refine ⟨h₁,h₂,(QuotientGroup.quotientMulEquivOfEq h₁).trans
    ((QuotientGroup.quotientKerEquivRange (toCover R).onH0).trans
      (MulEquiv.subgroupCongr h₂)), fun _ => rfl⟩

end Langlands.Stabilization.Descent
