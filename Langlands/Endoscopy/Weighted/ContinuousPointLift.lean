import Langlands.Endoscopy.Weighted.ReferenceLocalInvariant
import Langlands.Endoscopy.Weighted.WeylEnlargement

/-! # Evaluation on a pair of lifted points with extendible cochains -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal WeylCup

section Boundaries
variable {W F Ω : Type} [Group W] [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsIntegral F Ω]
  [MulDistribMulAction W Ωˣ] {π : W →* Gal(Ω/F)}
  (hd : DenseRange π) (ha : ∀ w (m : Ωˣ), π w • m = w • m)
  {U V A B R S : Type*} [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B]
  [CommGroup R] [CommGroup S] {X : TorusComplex W U V} {L : TorusComplex W A B}
  {Y : TorusComplex W R S} {p : L.Map Y} {x x' : (W → U) × V} {z z' : (W → R) × S}

/-- Recover extension tests before two translations from the tests after them. -/
theorem WeylCup.LocalLogs.undo (hx : X.IsCycle x) (hz : Y.IsCycle z)
    (hx' : X.IsCycle x') (hz' : Y.IsCycle z') (E : TorusLogCup X p Ωˣ)
    (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)
    (r : LocalLogs π X p x' z') (a : U) (b : R)
    (ex : x' = x * X.boundary a) (ez : z' = z * Y.boundary b) :
    ∃ l : LocalLogs π X p x z, l.value hx hz E h₀ h₁ hd ha = r.value hx' hz' E h₀ h₁ hd ha := by
  subst x' z'
  have h₁x : ExtendsLocally π (fun g => x.1 g) := by
    have he := r.first.comp₂ (r.geo₀ a) (fun v w => v / (a⁻¹ * w))
    simpa only [Prod.fst_mul, Pi.mul_apply, TorusComplex.boundary, MonoidHom.id_apply,
      mul_div_cancel_right] using he
  have h₁z : ExtendsLocally π (fun g => z.1 g) := by
    have he := r.second.comp₂ (r.dual₀ b) (fun v w => v / (b⁻¹ * w))
    simpa only [Prod.fst_mul, Pi.mul_apply, TorusComplex.boundary, MonoidHom.id_apply,
      mul_div_cancel_right] using he
  have m : LocalLogs π X p x (z * Y.boundary b) := { r with first := h₁x }
  have l : LocalLogs π X p x z := { m with second := h₁z }
  exact ⟨l,(LocalLogs.dual_boundary hd ha l hx hz E h₀ h₁ b hz' m).trans
    (LocalLogs.geometric_boundary hd ha m hx hz' E h₀ h₁ a hx' r).symm⟩

end Boundaries

namespace TorusEnlargement
variable {W F : Type} [Group W] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [MulDistribMulAction W (SeparableClosure F)ˣ]
  {π : W →* Gal(SeparableClosure F/F)} (d : IsWeilProjection π)
  (ha : ∀ (w : W) (m : (SeparableClosure F)ˣ), Units.map (π w).toMonoidHom m = w • m)
  {U V R S A B J K : Type*} [CommGroup U] [CommGroup V] [CommGroup R] [CommGroup S]
  [CommGroup A] [CommGroup B] [CommGroup J] [CommGroup K]
  {C : TorusComplex Gal(SeparableClosure F/F) U V} {D : TorusComplex W R S}
  (E : TorusEnlargement C A) (H : TorusEnlargement D B)
  {L : TorusComplex W J K} {p : L.Map (restrict (MonoidHom.id W) H.full)}
  (T : TorusLogCup (restrict π E.full) p (SeparableClosure F)ˣ)
  (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)
  (P : E.point.Pairing H.cochain)

/-- Adjointness of inclusion and projection with the continuous local
invariant formula on those inputs where the cochains and orbits extend. -/
def FiniteNatural : Prop :=
  ∀ y z (hy : E.point.IsCycle y) (hz : H.full.IsCycle z)
    (r : LocalLogs π (restrict π E.full) p (pull π (E.includeFull.push y))
      (pull (MonoidHom.id W) z)),
    P.pair y (H.dropPoint.push z) = (localPhase F (r.value
      (cycle π (E.includeFull.cycle hy)) (cycle (MonoidHom.id W) hz) T h₀ h₁ d.dense ha)).toMul

namespace PointLift
variable {E H} (Q : C.Pairing D)
  {x : (Gal(SeparableClosure F/F) → U) × V} {z : (W → R) × S} (e : E.PointLift x) (f : H.PointLift z)
  (hp : TorusComplex.Natural E.forgetPoint H.includeCochain P Q)
  (ht : E.FiniteNatural d ha H T h₀ h₁ P)

include hp ht in
theorem continuous_pair (hx : C.IsCycle x) (hz : D.IsCycle z)
    (r : LocalLogs π (restrict π E.full) p (pull π e.representative)
      (pull (MonoidHom.id W) f.representative)) :
    Q.pair x z = (localPhase F (r.value (WeylCup.cycle π (e.cycle hx))
      (WeylCup.cycle (MonoidHom.id W) (f.cycle hz)) T h₀ h₁ d.dense ha)).toMul := by
  have hy := E.liftPoint_cycle hx _ e.fixed
  have hw := H.liftPoint_cycle hz _ f.fixed
  have hv := E.includeFull.cycle hy
  have hs := H.includeFull.cycle hw
  obtain ⟨l,hl⟩ := LocalLogs.undo d.dense ha (WeylCup.cycle π hv) (WeylCup.cycle (MonoidHom.id W) hs)
    (WeylCup.cycle π (e.cycle hx)) (WeylCup.cycle (MonoidHom.id W) (f.cycle hz)) T h₀ h₁ r
    (1,e.a⁻¹) (1,f.a⁻¹) (congrArg (pull π) (E.reduce_eq x e.a))
    (congrArg (pull (MonoidHom.id W)) (H.reduce_eq z f.a))
  rw [← hl, ← ht _ _ hy hs l]
  exact (hp _ _ hy hz).symm

include hp ht in
theorem continuous_pair_of_eq (hx : C.IsCycle x) (hz : D.IsCycle z)
    {y w} (hy : E.full.IsCycle y) (hw : H.full.IsCycle w)
    (ex : e.representative = y) (ez : f.representative = w)
    (r : LocalLogs π (restrict π E.full) p (pull π y)
      (pull (MonoidHom.id W) w)) :
    Q.pair x z = (localPhase F (r.value (WeylCup.cycle π hy)
      (WeylCup.cycle (MonoidHom.id W) hw) T h₀ h₁ d.dense ha)).toMul := by
  subst y w
  exact continuous_pair d ha T h₀ h₁ P Q e f hp ht hx hz r

end PointLift
end TorusEnlargement
end Langlands.Endoscopy.Weighted
