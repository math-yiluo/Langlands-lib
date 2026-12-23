import Langlands.Endoscopy.Weighted.DiagramBarredLift
import Langlands.Endoscopy.Weighted.PinnedRootCoversProof

/-! # The induced lift in the coordinates of a selected pair of covers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard LocalDuality Multiplicative

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

universe u

namespace DiagramLieData

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
  {m a h b g : DiagramPinned F Ω} (X : DiagramLieData m a h b g)
  {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : EllipticRootBase D K B Γ V} (Y : EllipticRootFamily S) (L : S.Bar) (q : S.Lift)

/-- Coordinates of the two ambient groups, the simply connected cover and
    the induced group, before choosing a representative of the lift. -/
structure BarredCoordinates where
  ambient : X.D.Y ≃+ D.Y
  base : g.datum.Y ≃+ K.Y
  cover : X.E.Y ≃+ B.Y
  barred : h.datum.Y ≃+ ((Y.bar L).P.Gs ((Y.proj L).project q)).datum.Y
  inclusion : ∀ y, ambient (X.C.g y) = S.i (base y)
  derived : ∀ y, base (X.C.e y) = S.j (cover y)
  placement : ∀ y, ((Y.bar L).P.Gs ((Y.proj L).project q)).placement.characters
    (cover (X.C.h y)) = barred y
  ambientRoots : base '' Set.range g.datum.datum.coroot = Set.range K.datum.coroot
  sc : ∀ i, ∃ j, S.j (B.datum.coroot j) = K.datum.coroot i
  coroots : barred '' Set.range h.datum.datum.coroot =
    Set.range ((Y.bar L).P.Gs ((Y.proj L).project q)).datum.datum.coroot
  star : ∀ σ : Ω ≃ₐ[F] Ω, ∃ γ : Γ, ∀ y, barred ((pinningStar h.pin σ).val.coweightEquiv y) =
    (((Y.bar L).P.Gs ((Y.proj L).project q)).action γ).val.coweightEquiv (barred y)

namespace BarredCoordinates

variable {X Y L q} (C : X.BarredCoordinates Y L q)

theorem restrict (y : X.E.Y) : C.ambient (X.T.f y) = S.i (S.j (C.cover y)) := by
  rw [← X.C.lift, C.inclusion, C.derived]

include C in
theorem injective : Function.Injective S.j := by
  intro u v huv
  obtain ⟨y, rfl⟩ := C.cover.surjective u
  obtain ⟨z, rfl⟩ := C.cover.surjective v
  apply congrArg C.cover
  apply X.T.inj_f
  apply C.ambient.injective
  rw [C.restrict, C.restrict, huv]

theorem roots (y : X.E.Y) (hy : X.C.e y ∈ Set.range g.datum.datum.coroot) :
    C.cover y ∈ Set.range B.datum.coroot := by
  have hm := Set.mem_image_of_mem C.base hy
  rw [C.ambientRoots, C.derived] at hm
  obtain ⟨i, hi⟩ := hm
  obtain ⟨j, hj⟩ := C.sc i
  exact ⟨j, C.injective (hj.trans hi)⟩

/-- Evaluate a representative of the ambient lift on the pinned torus. -/
def parameter (z : S.X.fixedM) : X.D.Y →+ Additive ℂˣ where
  toFun y := Additive.ofMul ((S.X.s * z.val) (ofAdd (C.ambient y)))
  map_zero' := by simp
  map_add' x y := by
    simp
    exact add_add_add_comm _ _ _ _

def lift (z : S.X.fixedM) (hz : QuotientGroup.mk (S.X.s * z.val) = q.val) :
    X.BarredLift Y L q (C.parameter z) where
  z := z
  lift := hz
  ambient := C.ambient.toAddMonoidHom
  parameter _ := rfl
  cover := C.cover
  restrict := C.restrict
  roots := C.roots
  barred := C.barred
  coroots := C.coroots
  torus := C.placement
  star := C.star

/-- Read the parameter of the transfer chart in the ambient dual torus. -/
def point (s : X.D.Y →+ Additive ℂˣ) : DualTorus D :=
  (s.comp C.ambient.symm.toAddMonoidHom).toMultiplicative

/-- Equality of classes modulo the fixed ambient centre suffices, even if
    the chart uses a different representative from the one exhibiting `q`. -/
def liftAt (s : X.D.Y →+ Additive ℂˣ) (hs : QuotientGroup.mk (C.point s) = q.val) :
    X.BarredLift Y L q s := by
  have hm : S.X.s⁻¹ * C.point s ∈ S.X.fixedM := by
    obtain ⟨w, hw⟩ := q.property
    have hv := S.X.fixed_le (QuotientGroup.eq.mp (hw.trans hs.symm))
    have he : w.val * ((S.X.s * w.val)⁻¹ * C.point s) = S.X.s⁻¹ * C.point s := by
      apply mul_left_cancel (a := S.X.s)
      exact (mul_assoc S.X.s w.val ((S.X.s * w.val)⁻¹ * C.point s)).symm.trans
        ((mul_inv_cancel_left (S.X.s * w.val) (C.point s)).trans
          (mul_inv_cancel_left S.X.s (C.point s)).symm)
    rw [← he]
    exact S.X.fixedM.mul_mem w.property hv
  let z : S.X.fixedM := ⟨S.X.s⁻¹ * C.point s, hm⟩
  have hz : S.X.s * z.val = C.point s := mul_inv_cancel_left S.X.s (C.point s)
  have h : C.parameter z = s := by
    apply DFunLike.ext
    intro y
    change Additive.ofMul ((S.X.s * z.val) (ofAdd (C.ambient y))) = s y
    rw [hz]
    exact congrArg s (C.ambient.symm_apply_apply y)
  exact h ▸ C.lift z (by rw [hz, hs])

end BarredCoordinates
end DiagramLieData

namespace PinnedRootCoversProof

variable {D K B M A Z H G : BasedDatum.{0,0,0}}

private def relabelY {U U' : BasedDatum.{0,0,0}} (e : U = U') : U.Y ≃+ U'.Y := by
  subst U'
  exact AddEquiv.refl _

private theorem relabel_roots {U U' : BasedDatum.{0,0,0}} (e : U = U') :
    relabelY e '' Set.range U.datum.coroot = Set.range U'.datum.coroot := by
  subst U'
  exact Set.image_id _

private theorem relabel_maps
    {D' B' M' A' Z' H' : BasedDatum.{0,0,0}}
    {T : DiagramTorusMaps D M B A Z} {P : DiagramRootTable T} {C : DiagramAmbient P H G}
    {T' : DiagramTorusMaps D' M' B' A' Z'} {P' : DiagramRootTable T'}
    {C' : DiagramAmbient P' H' K}
    (d : D = D') (m : M = M') (b : B = B') (a : A = A') (z : Z = Z') (h : H = H') (g : G = K)
    (t : HEq T T') (p : HEq P P') (c : HEq C C')
    (i : K.Y →+ D'.Y) (j : B'.Y →+ K.Y) (v : B'.Y →+ H'.Y)
    (hi : C'.g = i.toIntLinearMap) (hj : C'.e = j.toIntLinearMap)
    (hv : ∀ y, C'.h (v y) = y) :
    (∀ y, relabelY d (C.g y) = i (relabelY g y)) ∧
    (∀ y, relabelY g (C.e y) = j (relabelY b y)) ∧
    (∀ y, v (relabelY b (C.h y)) = relabelY h y) := by
  subst D' M' B' A' Z' H' K
  cases t
  cases p
  cases c
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩
  · rw [hi]
    rfl
  · rw [hj]
    rfl
  · exact C.h.injective (hv (C.h y))

variable {k Γ : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ] {π : UnramifiedQuotient k Γ}

private theorem pinned_eq {ρ : StarAction Γ M} (p : UnramifiedPinning π M ρ) :
    p.pinned.datum = M := by cases p; rfl

private theorem relabel_star {ρ : StarAction Γ M} (p : UnramifiedPinning π M ρ)
    (σ : Gal(SeparableClosure k/k)) (y : p.pinned.datum.Y) :
    relabelY (pinned_eq p) ((pinningStar p.pinned.pin σ).val.coweightEquiv y) =
      (ρ (π.proj σ)).val.coweightEquiv (relabelY (pinned_eq p) y) := by
  cases p with
  | ofPin m μ hm =>
    have he : μ (π.proj σ) = pinningStar m.pin σ := DFunLike.congr_fun hm σ
    rw [he]
    rfl

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : EllipticRootBase D K B Γ V} {Y : EllipticRootFamily S}
  {p : Y.Pinnings π} {x : Y.diagram.Common}

/-- The chosen cover diagram in pinning coordinates has the required
    comparisons for every representative of the selected lift. -/
theorem barredCoordinates (Q : p.CoverAt x) :
    ∃ X : DiagramLieData (p.left x).pinned Q.a.pinned (p.right x).pinned Q.b.pinned p.G.pinned,
      X.firstMap = Q.firstMap ∧ X.secondMap = Q.secondMap ∧
      HEq X.T Q.T ∧ HEq X.P Q.table ∧ HEq X.C Q.C ∧
      Nonempty (X.BarredCoordinates Y x.val.2 x.val.1) := by
  obtain ⟨X, d, b, t, u, c, f₁, f₂⟩ := lieDiagram Q
  obtain ⟨hi, hj, hv⟩ := relabel_maps d (pinned_eq (p.left x)) b (pinned_eq Q.a)
    (pinned_eq Q.b) (pinned_eq (p.right x)) (pinned_eq p.G) t u c
    S.i S.j (Y.right x).placement.characters Q.ambient Q.sc Q.barred
  refine ⟨X, f₁, f₂, t, u, c, ⟨⟨relabelY d, relabelY (pinned_eq p.G), relabelY b,
    relabelY (pinned_eq (p.right x)), hi, hj, hv, relabel_roots _, ?_, relabel_roots _,
    fun σ => ⟨π.proj σ, relabel_star (p.right x) σ⟩⟩⟩⟩
  intro i
  obtain ⟨j, rfl⟩ := p.index.surjective i
  exact ⟨j, isCover_coroot p.derived j⟩

end PinnedRootCoversProof
end Langlands.Endoscopy.Weighted
