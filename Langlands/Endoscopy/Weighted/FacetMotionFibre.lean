import Langlands.Endoscopy.Weighted.FacetMotionGalois
import Langlands.Endoscopy.Weighted.FacetMotionCocharacters
import Langlands.Endoscopy.Weighted.FacetOriginFibre
import Langlands.Endoscopy.Weighted.FacetApartmentDescent
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof

/-! # Reduction fibres with a prescribed action on cocharacters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois LocalGalois.Separable Henniart.Laumon
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {C₀ : Chart R₀ P} {h : R ⊆ R₀} {j : C.G ⟶ C₀.G}
  {t : Transport R k} {S : SplitChart R₀ k}
  {l l' : D.X →ₗ[ℤ] ℤ} {g : GeometricLie.Points (SeparableClosure F) C.G}
  {L : (D.X →ₗ[ℤ] ℤ) → (D.X →ₗ[ℤ] ℤ) → Prop}

local notation "K" => SeparableClosure F
local notation "kbar" => AlgebraicClosure k

/-- The relation includes an image and a preimage for every fixed cocharacter,
and relates only fixed cocharacters. -/
structure Transport.DirectionRelation (t : Transport R k)
    (L : (D.X →ₗ[ℤ] ℤ) → (D.X →ₗ[ℤ] ℤ) → Prop) : Prop where
  fixed : ∀ {l l'}, L l l' → (∀ τ χ, l (t.weight τ χ) = l χ) ∧ (∀ τ χ, l' (t.weight τ χ) = l' χ)
  forward : ∀ l : D.X →ₗ[ℤ] ℤ, (∀ τ χ, l (t.weight τ χ) = l χ) → ∃ l', L l l'
  backward : ∀ l' : D.X →ₗ[ℤ] ℤ, (∀ τ χ, l' (t.weight τ χ) = l' χ) → ∃ l, L l l'

namespace Chart

/-- A geometric point conjugates the indicated cocharacters at every parameter. -/
def TransportsPair (C : Chart R P) (g : GeometricLie.Points K C.G)
    (l l' : D.X →ₗ[ℤ] ℤ) : Prop :=
  ∀ s : Kˣ, g * C.point (C.directionPoint l s) * g⁻¹ = C.point (C.directionPoint l' s)

theorem TransportsPair.inv (hg : C.TransportsPair g l l') : C.TransportsPair g⁻¹ l' l := by
  intro s
  rw [← hg s]
  group

theorem TransportsPair.galois (hg : C.TransportsPair g l l') (ht : C.Realizes t)
    (hl : ∀ τ χ, l (t.weight τ χ) = l χ) (hl' : ∀ τ χ, l' (t.weight τ χ) = l' χ)
    (σ : Gal(K/F)) : C.TransportsPair (σ • g) l l' := by
  intro s
  have he := congrArg (fun y : GeometricLie.Points K C.G => σ • y)
    (hg (Units.map σ.symm.toMonoidHom s))
  change σ • (_ * _ * g⁻¹) = σ • C.point _ at he
  rw [smul_mul', smul_mul', smul_inv'] at he
  have h₁ : σ • C.point (C.directionPoint l (Units.map σ.symm.toMonoidHom s)) =
      C.point (C.directionPoint l s) := ht.direction_equivariant hl σ s
  have h₂ : σ • C.point (C.directionPoint l' (Units.map σ.symm.toMonoidHom s)) =
      C.point (C.directionPoint l' s) := ht.direction_equivariant hl' σ s
  rwa [h₁, h₂] at he

theorem TransportsPair.at_uniformizer {m : rationalPoints C.G}
    (hg : C.TransportsPair (geometricPoint C.G m) l l') : C.MovesCocharacter m l l' := by
  let π := Units.map (algebraMap F K).toMonoidHom (ClassFieldTheory.Local.localUniformizer F)
  exact ⟨C.directionPoint l π, C.directionPoint l' π, C.characterValue_directionPoint l π,
    C.characterValue_directionPoint l' π, hg π⟩

theorem TransportsPair.eval (hg : C.TransportsPair g l l') (s : Kˣ)
    (a b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (ha : ∀ χ, Lie.characterValue (C.L.weight χ) a = s ^ l χ)
    (hb : ∀ χ, Lie.characterValue (C.L.weight χ) b = s ^ l' χ) :
    g * C.point a * g⁻¹ = C.point b := by
  have hu (n : D.X →ₗ[ℤ] ℤ) (c : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
      (hc : ∀ χ, Lie.characterValue (C.L.weight χ) c = s ^ n χ) : c = C.directionPoint n s := by
    apply EquivariantCharacterValueDescent.eq_of_characterValue_eq C.p.isSplitTorus
    intro χ
    obtain ⟨ψ, rfl⟩ := C.L.weight.surjective χ
    exact (hc ψ).trans (C.characterValue_directionPoint n s ψ).symm
  rw [hu l a ha, hu l' b hb]
  exact hg s

private theorem point_commutes (C : Chart R P)
    (a b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) : Commute (C.point a) (C.point b) := by
  unfold Commute SemiconjBy point
  simp only [mul_assoc, inv_mul_cancel_left]
  apply congrArg (C.g * ·)
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm a b]

private theorem transport_mul {H : Type*} [Group H] {x y a b m : H}
    (hm : m * x * m⁻¹ = y) (ha : Commute a x) (hb : Commute b y) :
    b * m * a * x * (b * m * a)⁻¹ = y := by
  have hmx : m * x = y * m := mul_inv_eq_iff_eq_mul.mp hm
  apply mul_inv_eq_iff_eq_mul.mpr
  calc
    b * m * a * x = b * (m * (a * x)) := by simp only [mul_assoc]
    _ = b * (m * x) * a := by rw [ha.eq, ← mul_assoc m, ← mul_assoc]
    _ = y * (b * m * a) := by rw [hmx, ← mul_assoc, hb.eq, mul_assoc, mul_assoc, mul_assoc]

/-- The prescribed cocharacters are unaffected by a shift on either side. -/
theorem TransportsPair.translate (hg : C.TransportsPair g l l')
    (a b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    C.TransportsPair (C.point b * g * (C.point a)⁻¹) l l' := by
  intro s
  exact transport_mul (hg s) (C.point_commutes a _).inv_left (C.point_commutes b _)

theorem TransportsPair.untranslate (hg : C.TransportsPair g l l')
    (a b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    C.TransportsPair ((C.point b)⁻¹ * g * C.point a) l l' := by
  intro s
  exact transport_mul (hg s) (C.point_commutes a _) (C.point_commutes b _).inv_left

namespace OriginModel

variable (M : C₀.OriginModel S)
  {a b : Lie.AffinePoints C₀.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
  {z : GeometricLie.Points (AlgebraicClosure k) S.G}

/-- The reduction fibre in the subgroup with the prescribed direction pairs. -/
def motionFibre (C : Chart R P) (j : C.G ⟶ C₀.G)
    (a b : Lie.AffinePoints C₀.p.toSplitPinning.torus.toGrp K)
    (z : GeometricLie.Points kbar S.G) (L : (D.X →ₗ[ℤ] ℤ) → (D.X →ₗ[ℤ] ℤ) → Prop) :
    Set (GeometricLie.Points K C.G) :=
  {g | M.ShiftedFibre a b z (g ≫ j.hom.hom) ∧ ∀ l l', L l l' → C.TransportsPair g l l'}

/-- Geometric attainability of the reduction with the specified direction pairs,
formulated directly at the origin, with no shifts or Galois operators. -/
def reachesMotion (C : Chart R P) (j : C.G ⟶ C₀.G) (z : GeometricLie.Points kbar S.G)
    (L : (D.X →ₗ[ℤ] ℤ) → (D.X →ₗ[ℤ] ℤ) → Prop) : Prop :=
  ∃ (g : GeometricLie.Points K C.G) (s : M.model.integralSections),
    (sectionsEquiv C₀.G).symm (M.model.integralPointMap s) = g ≫ j.hom.hom ∧
    M.reduce s = z ∧ ∀ l l', L l l' → C.TransportsPair g l l'

theorem motionFibre_nonempty_iff (hj : C₀.Restricts C h j) :
    (M.motionFibre C j a b z L).Nonempty ↔ M.reachesMotion C j z L := by
  obtain ⟨a', ha, -⟩ := hj.torus a
  obtain ⟨b', hb, -⟩ := hj.torus b
  constructor
  · rintro ⟨g, ⟨s, hs, hr⟩, hg⟩
    refine ⟨C.point b' * g * (C.point a')⁻¹, s, ?_, hr,
      fun l l' hl => (hg l l' hl).translate a' b'⟩
    rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, ha, hb, hs]
  · rintro ⟨g, s, hs, hr, hg⟩
    refine ⟨(C.point b')⁻¹ * g * C.point a', ⟨s, ?_, hr⟩,
      fun l l' hl => (hg l l' hl).untranslate a' b'⟩
    rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, ha, hb, hs]
    group

/-- Galois stability of the ambient reduction fibre implies stability in the
subgroup with the direction constraints imposed. -/
theorem motionFibre_stable (ht : C.Realizes t) (hL : t.DirectionRelation L)
    (hs : ∀ σ : Gal(K/F), ∀ y, M.ShiftedFibre a b z y → M.ShiftedFibre a b z (σ • y))
    (σ : Gal(K/F)) (x : GeometricLie.Points K C.G) (hx : x ∈ M.motionFibre C j a b z L) :
    σ • x ∈ M.motionFibre C j a b z L := by
  refine ⟨?_, fun l l' hl => (hx.2 l l' hl).galois ht (hL.fixed hl).1 (hL.fixed hl).2 σ⟩
  rw [Restricts.galois_comp (C := C₀) (E := C) (j := j) σ x]
  exact hs σ _ hx.1

end OriginModel
end Chart
end Langlands.Endoscopy.Weighted.Facet
