import Langlands.Endoscopy.MW.MatrixDatum
import Langlands.Endoscopy.MW.MatrixCentreProof
import Langlands.Endoscopy.MW.DualTwistProof

/-! # Recovering the pinned coordinates of an endoscopic datum -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality Parameter SemidirectProduct

attribute [local instance] geometricAffine
set_option maxHeartbeats 1200000

namespace MatrixChart
variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d : GaloisPinningData F (AlgebraicClosure F) G} {W : Type} [Group W] [TopologicalSpace W]
  {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} {θ : G ≅ G}
  (C : MatrixChart d ρ θ)

private def rep : LGroup d ρ.toMonoidHom →* ComplexGL C.L.n × W :=
  C.L.group.subtype.comp C.coordinates

private theorem rep_injective : Function.Injective C.rep := by
  intro x y h
  exact C.bijective.1 (Subtype.ext h)

private theorem rep_inl (g : DualPoints d) : C.rep (inl g) = (C.R.rationalMatrix g, (1 : W)) := by
  change (C.R.rationalMatrix g * C.σ 1, (1 : W)) = _
  rw [map_one, mul_one]

private theorem rep_twist (A : MulAut (LGroup d ρ.toMonoidHom))
    (hA : ExtendsTwist d ρ.toMonoidHom θ A) (x : LGroup d ρ.toMonoidHom) :
    C.rep (A x) = (C.L.twist, (1 : W)) * C.entry x * (C.L.twist, (1 : W))⁻¹ := by
  rw [DualTwist.eval d θ ρ.toMonoidHom A hA x]
  refine Prod.ext ?_ ?_
  · change C.R.rationalMatrix (dualPointTwist d θ x.left) * C.σ x.right =
      C.L.twist * (C.R.rationalMatrix x.left * C.σ x.right) * C.L.twist⁻¹
    rw [← C.twist, mul_assoc, mul_assoc, (C.commute x.right).inv_left.eq]
    group
  · change x.right = 1 * x.right * 1⁻¹
    rw [one_mul, inv_one, mul_one]

theorem conj_iff (A : MulAut (LGroup d ρ.toMonoidHom)) (hA : ExtendsTwist d ρ.toMonoidHom θ A)
    (s : DualPoints d) (a : WeilCocycles d ρ) (x : LGroup d ρ.toMonoidHom) :
    inl s * A x * (inl s)⁻¹ = shift d ρ a x ↔
      (C.twistedEntry s, (1 : W)) * C.entry x * (C.twistedEntry s, (1 : W))⁻¹ =
        (C.matrixCocycle a x.right, (1 : W)) * C.entry x := by
  have h : (C.twistedEntry s, (1 : W)) =
      (C.R.rationalMatrix s, (1 : W)) * (C.L.twist, (1 : W)) := Prod.ext rfl (one_mul _).symm
  rw [← C.rep_injective.eq_iff, shift, map_mul, map_mul, map_inv, map_mul,
    rep_inl, rep_inl, C.rep_twist A hA, h, mul_inv_rev]
  simp only [mul_assoc]
  rfl

private theorem cocycle_class {a : WeilCocycles d ρ}
    (D : Data.EndoscopicDatum C.L (C.matrixCocycle a)) (c : WeilCocycles d ρ)
    (hc : C.matrixCocycle c = D.cocycle) : centralClass _ _ a = centralClass _ _ c := by
  rw [(matrixCentre C).2.2.2.2 a c, hc]
  exact D.cohomologous

theorem describes_unique (A : MulAut (LGroup d ρ.toMonoidHom))
    (hA : ExtendsTwist d ρ.toMonoidHom θ A) (a : WeilCocycles d ρ)
    (D : Data.EndoscopicDatum C.L (C.matrixCocycle a)) : ∃! z, C.Describes A a D z := by
  have hs := D.s_mem
  rw [C.dual_eq] at hs
  obtain ⟨s, hs⟩ := hs
  have he : C.twistedEntry s = D.s := by rw [twistedEntry, hs, inv_mul_cancel_right]
  obtain ⟨c, hc, hu⟩ := (C.matrixCocycle_iff _).mp D.isCocycle
  refine ⟨(s, c), ⟨he, hc, C.cocycle_class D c hc, ?_⟩, ?_⟩
  · intro x hx
    apply (C.conj_iff A hA s c x).mpr
    rw [he, hc]
    exact D.conj _ hx
  · rintro ⟨y, b⟩ hb
    refine Prod.ext (C.faithful ?_) (hu b hb.2.1)
    exact mul_right_cancel (hb.1.trans he.symm)

section
variable {L : Data.TwistedMatrixLGroup W} {a b : W → ComplexGL L.n}

private def change
    (h : ∀ D : Data.EndoscopicDatum L a, Data.Cohomologous L.toMatrixLGroup b D.cocycle)
    (D : Data.EndoscopicDatum L a) : Data.EndoscopicDatum L b where
  group := D.group
  le := D.le
  isClosed := D.isClosed
  s := D.s
  s_mem := D.s_mem
  semisimple := D.semisimple
  dual_eq := D.dual_eq
  split := D.split
  cocycle := D.cocycle
  isCocycle := D.isCocycle
  cohomologous := h D
  conj := D.conj

/-- Reindex the reference class representative without changing the actual cocycle. -/
private theorem changeEquiv
    (h : ∀ D : Data.EndoscopicDatum L a, Data.Cohomologous L.toMatrixLGroup b D.cocycle)
    (k : ∀ D : Data.EndoscopicDatum L b, Data.Cohomologous L.toMatrixLGroup a D.cocycle) :
    ∃ e : Data.EndoscopicDatum L a ≃ Data.EndoscopicDatum L b,
      (∀ D, (e D).group = D.group ∧ (e D).s = D.s ∧ (e D).cocycle = D.cocycle) ∧
      ∀ D E x, Data.EndoscopicDatum.IsEquivalence (e D) (e E) x ↔
        Data.EndoscopicDatum.IsEquivalence D E x := by
  let e : Data.EndoscopicDatum L a ≃ Data.EndoscopicDatum L b :=
    ⟨change h, change k, fun D => by cases D; rfl, fun D => by cases D; rfl⟩
  exact ⟨e, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => Iff.rfl⟩

end

private theorem reindex {a b : WeilCocycles d ρ} (hab : centralClass _ _ a = centralClass _ _ b)
    (D : Data.EndoscopicDatum C.L (C.matrixCocycle a)) :
    Data.Cohomologous C.L.toMatrixLGroup (C.matrixCocycle b) D.cocycle := by
  obtain ⟨c, hc, _⟩ := (C.matrixCocycle_iff _).mp D.isCocycle
  rw [← hc, ← (matrixCentre C).2.2.2.2 b c]
  exact hab.symm.trans (C.cocycle_class D c hc)

end MatrixChart

theorem matrixDatum : MatrixDatumStatement := by
  intro F _ G _ _ d W _ _ ρ θ C
  exact ⟨fun A hA => ⟨C.conj_iff A hA, C.describes_unique A hA⟩,
    fun _ _ h => MatrixChart.changeEquiv (C.reindex h) (C.reindex h.symm)⟩

end Langlands.Endoscopy.MW
