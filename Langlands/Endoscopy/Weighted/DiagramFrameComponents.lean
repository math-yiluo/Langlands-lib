import Langlands.Endoscopy.Weighted.DiagramFrameTwist
import Langlands.Endoscopy.Weighted.DiagramTorusComponentsProof
import Langlands.Endoscopy.Weighted.DiagramUnramifiedProof
import Langlands.Endoscopy.Weighted.DiagramWeylChangeIdentities

/-! # Geometric components at a torsion match in a rational frame -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramFrame
open GroupScheme CharZeroLocalField GaloisPointComparison DiagramTorusComponents

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
attribute [local instance] affineS affineW Logarithm.affineG

universe v l
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} (P : DiagramFrame D)
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F Ω)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F Ω)
local notation "s₁" => affinePointsTarget P.S.toGrp P.s 𝔸
local notation "w₁" => affinePointsTarget P.W.toGrp (P.w ≫ P.s) 𝔸

/-- The composite of the two torus identifications in the moving frame. -/
def referenceIso : (𝕋).obj P.S ≅ (𝕋).obj D.T := (𝕋).mapIso P.f ≪≫ P.c

theorem referenceIso_action :
    (𝔹).map P.β.asIso.hom ≫ CommGroupScheme.groupHom P.referenceIso.hom =
      CommGroupScheme.groupHom P.referenceIso.hom ≫ (𝔹).map D.α.asIso.hom := by
  have hcomm := DiagramUnramifiedProof.innerIso_sectionOver_comm D.θ.asIso.hom _
    (DiagramRegularWeylProof.v_fixed D P.g₀)
  have hconj : CommGroupScheme.groupHom P.referenceIso.hom ≫ (𝔹).map D.t =
      (𝔹).map (CommGroupScheme.groupHom P.f.hom ≫ P.s₀) ≫
        (((𝔹).obj D.G).innerIso (GeometricLie.sectionOver Ω
          (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 P.g₀))).hom := by
    rw [Functor.map_comp, Category.assoc]
    change (𝔹).map (CommGroupScheme.groupHom P.f.hom) ≫
      CommGroupScheme.groupHom P.c.hom ≫ (𝔹).map D.t = _
    exact congrArg (fun f => (𝔹).map (CommGroupScheme.groupHom P.f.hom) ≫ f) P.second
  have : Mono ((𝔹).map D.t).hom.hom :=
    (IsClosedSubgroup.baseChange (algebraBaseMap F Ω) D.maxT.2.1).mono_overHom
  apply eq_of_comp_eq_of_mono ((𝔹).map D.t)
  rw [Category.assoc, hconj, ← Category.assoc, ← Functor.map_comp, ← P.restrict,
    Functor.map_comp, Category.assoc, ← hcomm, ← Category.assoc, ← hconj, Category.assoc,
    ← Functor.map_comp, D.restrict, Functor.map_comp, Category.assoc]

namespace ResidualTwist
variable {P} (R : P.ResidualTwist O δ)

theorem fixed_le : (w₁).range ≤ R.twist.N := by
  rintro _ ⟨v, rfl⟩
  refine ⟨affinePointsTarget P.W.toGrp R.a 𝔸 v, ?_⟩
  rw [← affinePointsTarget_comp_apply, R.square]

theorem center_inf : twistCenter (B.ad R.twist.base).toMonoidHom ⊓ R.twist.N ≤ (w₁).range := by
  rintro x ⟨hx, d, rfl⟩
  have := IsConnectedFixed.mono_hom R.twist.neutral
  have h := mem_range_of_mem_center_affine R.twist.i R.red R.a R.maximal
    (affinePointsTarget_injective R.twist.i) d hx.1
  rwa [R.square] at h

/-- The fixed center accounts for the components of the fixed torus. -/
theorem split (hp : D.HasPinning) : ∀ x ∈ (s₁).range, x ∈ B.centralizer R.twist.base →
    ∃ c ∈ twistCenter (B.ad R.twist.base).toMonoidHom, c⁻¹ * x ∈ (w₁).range := by
  obtain ⟨p, θ, c, hθ, hc⟩ := hp
  have : Mono P.s.hom.hom := P.maxS.2.1.mono_overHom
  let g := D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 P.g₀ *
    P.Gsc.affinePointsTarget (P.l ≫ P.j) 𝔸 P.g₁
  have heg : CommGroupScheme.groupHom (P.referenceIso ≪≫ c).hom ≫ p.inclusion =
      (𝔹).map P.s ≫ (((𝔹).obj D.G).innerIso (GeometricLie.sectionOver Ω g)).hom := by
    change (CommGroupScheme.groupHom P.referenceIso.hom ≫ CommGroupScheme.groupHom c.hom) ≫
      p.inclusion = _
    rw [Category.assoc, hc]
    exact DiagramWeylChange.conjugatesTori_trans P.first P.second
  have he := groupHom_trans_torusIso p θ P.referenceIso c ((𝔹).map D.t)
    ((𝔹).map D.θ.asIso.hom) ((𝔹).map D.α.asIso.hom) ((𝔹).map P.β.asIso.hom)
    (by rw [hθ, Functor.mapIso_hom]) hc
    (by rw [← Functor.map_comp, D.restrict, Functor.map_comp]) P.referenceIso_action
  rintro _ ⟨y, rfl⟩ hx
  have hy : affinePointsTarget P.S.toGrp P.β.asIso.hom 𝔸 y = y := by
    apply affinePointsTarget_injective P.s
    rw [← affinePointsTarget_comp_apply, ← R.restrict, affinePointsTarget_comp_apply,
      ← R.twist.action]
    exact (mem_centralizer_iff B _ _).mp hx
  obtain ⟨u, hu⟩ := exists_mul_inv_mem_center_affine D.redG P.s P.maxS
    R.twist.α R.twist.pos R.twist.power P.β R.restrict.symm P.w P.fixed
    p θ (P.referenceIso ≪≫ c) _ heg he y hy
  exact exists_twistCenter_of_mul_inv B _ _ _ R.fixed_le (N_le_centralizer R.twist)
    hx ⟨u, rfl⟩ hu

/-- The full centralizer and neutral stabilizer of a regular translate. -/
theorem components (hp : D.HasPinning) (g : D.G.affinePoints 𝔸) (hg : g ∈ (s₁).range)
    (hδ : IsMulCommutative (B.centralizer (B.left g R.twist.base))) :
    B.centralizer (B.left g R.twist.base) = twistCenter (B.ad R.twist.base).toMonoidHom ⊔ (w₁).range ∧
    B.centralizer (B.left g R.twist.base) ≤ R.twist.I ∧
    B.centralizer (B.left g R.twist.base) ⊓ R.twist.N = (w₁).range ∧
    IsGeometricTorusPart B (B.left g R.twist.base) (w₁).range ∧
    ∀ {V : Type l} [MulAction (D.G.affinePoints 𝔸) V] (exp : V → D.G.affinePoints 𝔸) (U : Set V)
      (z : V), z ∈ U → exp z = g → Set.InjOn exp U →
      (∀ a : D.G.affinePoints 𝔸, a • z ∈ U) →
      (∀ a : D.G.affinePoints 𝔸, exp (a • z) = a * exp z * a⁻¹) →
      MulAction.stabilizer (D.G.affinePoints 𝔸) z ⊓ R.twist.N = (w₁).range ∧
      HasAllRoots (MulAction.stabilizer (D.G.affinePoints 𝔸) z ⊓ R.twist.N) := by
  have hR : ∀ x ∈ (s₁).range, ∀ y ∈ (s₁).range, Commute x y := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change (s₁) a * (s₁) b = (s₁) b * (s₁) a
    rw [← map_mul, ← map_mul, DiagramGeometricClassProof.points_mul_comm P.S]
  have hWR : (w₁).range ≤ (s₁).range := by
    rintro _ ⟨v, rfl⟩
    exact ⟨_, (affinePointsTarget_comp_apply P.w P.s v).symm⟩
  have hcent : ∀ a, (∀ w ∈ (w₁).range, Commute a w) → a ∈ (s₁).range := fun a ha =>
    mem_range_of_commute_affine P.s P.w P.torus P.centralizer a fun v => ha _ ⟨v, rfl⟩
  exact (DiagramTorusComponents.core B R.twist.base (s₁).range (w₁).range R.twist.N hR hWR
    R.fixed_le (N_le_centralizer R.twist) hcent R.center_inf (relIndex_N_ne_zero D.redG R.twist)
    (hasAllRoots_range_affine P.torus _) (R.split hp)).2 g hg hδ

end ResidualTwist
end Langlands.Endoscopy.Weighted.DiagramFrame
