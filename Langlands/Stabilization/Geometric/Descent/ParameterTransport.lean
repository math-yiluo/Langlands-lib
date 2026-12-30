import Langlands.Stabilization.Geometric.Descent.ParameterRealization
import Langlands.Stabilization.Elliptic.PairExtensionComparisonProof
import Langlands.Stabilization.Elliptic.DualRealization.Transport

/-! # Weyl transport of the Galois extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.KottwitzBoundaryProof

variable {F : Type} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {a : Choice F G} {M : DualModel F G L}
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "T" => centreRep (Elliptic.torusAction a)

/-- The matrix of a dual torus point, in additive coordinates. -/
def point (M : DualModel F G L) (a : Choice F G) (t : centreRep (Elliptic.torusAction a)) :=
  M.embed a (mulPoint a t)

theorem point_injective (M : DualModel F G L) (a : Choice F G) : Function.Injective (point M a) := by
  intro t u h
  exact congrArg (addPoint a) ((M.isDual a).1 h)

theorem point_add (t u : T) : point M a (t + u) = point M a t * point M a u := by
  unfold point
  rw [← map_mul]
  rfl

variable [NumberField F] {D D' : GaloisEllipticDatum F L}
  {t u : centreRep (Elliptic.torusAction a)} {x y : ComplexGL L.n}

/-- Two elements with the same action on the torus differ by a torus point. -/
theorem Realizes.mem_of_action (h : Realizes a M t D) (hx : x ∈ L.dual) (hy : y ∈ D.D.dual)
    (he : ∀ v, x * point M a v * x⁻¹ = y * point M a v * y⁻¹) : x ∈ D.D.dual := by
  have hm : y⁻¹ * x ∈ (M.embed a).range := by
    rw [← (M.isDual a).2.2.2.1]
    refine ⟨L.dual.mul_mem (L.dual.inv_mem (D.D.le hy)) hx, Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨z, rfl⟩
    have hz : x * M.embed a z * x⁻¹ = y * M.embed a z * y⁻¹ := he (addPoint a z)
    calc
      _ = y⁻¹ * (y * M.embed a z * y⁻¹) * x := by group
      _ = _ := by rw [← hz]; group
  simpa using D.D.dual.mul_mem hy (h.2.1 hm)

theorem Realizes.outKernel_iff (h : Realizes a M t D) (hx : x ∈ D.D.aut) :
    x ∈ D.D.outKernel ↔ x ∈ D.D.dual := by
  constructor
  · rintro ⟨_, y, hy, he⟩
    exact h.mem_of_action hx.1 hy fun v => he _ (h.2.1 ⟨mulPoint a v, rfl⟩)
  · exact fun hs => ⟨hx, x, hs, fun _ _ => rfl⟩

variable {W : Type} [Group W]
  [DistribMulAction W (centreRep (Elliptic.torusAction a))] {w v : W}

/-- A matrix representative of a Weyl transformation on the common torus. -/
def Represents {a : Choice F G} (M : DualModel F G L) {W : Type} [Group W]
    [DistribMulAction W (centreRep (Elliptic.torusAction a))] (w : W) (x : ComplexGL L.n) : Prop :=
  x ∈ L.dual ∧ ∀ z : centreRep (Elliptic.torusAction a),
    x * point M a z * x⁻¹ = point M a (w • z)

namespace Represents

omit [NumberField F]
variable (hx : Represents (a := a) M w x)
include hx

theorem mul (hy : Represents (a := a) M v y) : Represents (a := a) M (w * v) (x * y) := by
  refine ⟨L.dual.mul_mem hx.1 hy.1, fun z => ?_⟩
  rw [mul_smul, ← hx.2, ← hy.2]
  group

theorem inv : Represents (a := a) M w⁻¹ x⁻¹ := by
  refine ⟨L.dual.inv_mem hx.1, fun z => ?_⟩
  have he := hx.2 (w⁻¹ • z)
  rw [smul_inv_smul] at he
  rw [← he]
  group

theorem conjugated {σ : Γ} {g : ComplexGL L.n} (hg : (g, σ) ∈ L.group)
    (hg' : ∀ z, g * M.embed a z * g⁻¹ = M.embed a (PairLift.act a σ z))
    (hσ : ∀ z : T, (centreRep (Elliptic.torusAction a)).ρ σ (w • z) =
      v • (centreRep (Elliptic.torusAction a)).ρ σ z) :
    Represents (a := a) M v (g * x * g⁻¹) := by
  constructor
  · change (g * x * g⁻¹, (1 : Γ)) ∈ L.group
    have h : (x, (1 : Γ)) ∈ L.group := hx.1
    simpa using L.group.mul_mem (L.group.mul_mem hg h) (L.group.inv_mem hg)
  · intro z
    have hact (b : T) : g * point M a b * g⁻¹ =
        point M a ((centreRep (Elliptic.torusAction a)).ρ σ b) := hg' (mulPoint a b)
    obtain ⟨b, rfl⟩ : ∃ b : T, (centreRep (Elliptic.torusAction a)).ρ σ b = z := by
      refine ⟨(centreRep (Elliptic.torusAction a)).ρ σ⁻¹ z, ?_⟩
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [← hσ, ← hact b, ← hact (w • b), ← hx.2]
    group

end Represents

/-- The subgroup represented in the connected endoscopic dual group. -/
def innerWeyl (M : DualModel F G L) (a : Choice F G) (D : GaloisEllipticDatum F L)
    (W : Type) [Group W] [DistribMulAction W (centreRep (Elliptic.torusAction a))] : Subgroup W where
  carrier := {w | ∃ x ∈ D.D.dual, Represents (a := a) M w x}
  one_mem' := ⟨1, D.D.dual.one_mem, L.dual.one_mem, fun z => by simp⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, he⟩ ⟨y, hy, he'⟩
    exact ⟨_, D.D.dual.mul_mem hx hy, he.mul he'⟩
  inv_mem' := by
    rintro _ ⟨x, hx, he⟩
    exact ⟨_, D.D.dual.inv_mem hx, he.inv⟩

theorem Realizes.inner_iff (h : Realizes a M t D) (hx : Represents (a := a) M w x) :
    w ∈ innerWeyl M a D W ↔ x ∈ D.D.dual := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact h.mem_of_action hx.1 hy fun z => (hx.2 z).trans (he.2 z).symm
  · exact fun hs => ⟨x, hs, hx⟩

/-- The obstruction to transporting a torus lift over `σ` is precisely the
 Weyl coset defect of the representative. -/
theorem Realizes.transport_iff (h : Realizes a M t D) (hx : Represents (a := a) M w x)
    {σ : Γ} {g : ComplexGL L.n} (hg : (g, σ) ∈ D.D.group)
    (hg' : ∀ z, g * M.embed a z * g⁻¹ = M.embed a (PairLift.act a σ z))
    (hσ : ∀ z : T, (centreRep (Elliptic.torusAction a)).ρ σ (w • z) =
      v • (centreRep (Elliptic.torusAction a)).ρ σ z) :
    (x⁻¹ * g * x, σ) ∈ D.D.group ↔ w⁻¹ * v ∈ innerWeyl M a D W := by
  rw [h.inner_iff (hx.inv.mul (hx.conjugated (D.D.le hg) hg' hσ))]
  change _ ↔ (x⁻¹ * (g * x * g⁻¹), (1 : Γ)) ∈ D.D.group
  constructor
  · intro he
    simpa [mul_assoc] using D.D.group.mul_mem he (D.D.group.inv_mem hg)
  · intro he
    simpa [mul_assoc] using D.D.group.mul_mem he hg

/-- An isomorphism between realized data is detected by the central shift
 of the point and the action on the coset of the Weyl representative. -/
theorem Realizes.iso_iff (hG : IsConnectedReductive G)
    (h : Realizes a M t D) (h' : Realizes a M u D') (hx : Represents (a := a) M w x)
    (gal : Γ →* MulAut W)
    (hgal : ∀ (σ : Γ) (z : T), (centreRep (Elliptic.torusAction a)).ρ σ (w • z) =
      gal σ w • (centreRep (Elliptic.torusAction a)).ρ σ z) :
    D.IsIso D' x ↔ (∃ z, w • t = u + (centreInTorus hG a).hom z) ∧
      ∀ σ, w⁻¹ * gal σ w ∈ innerWeyl M a D W := by
  constructor
  · intro hi
    constructor
    · obtain ⟨c, hc, he⟩ := hi.2.2
      obtain ⟨z, rfl⟩ := (centreMatrix_range hG a M c).mpr hc
      refine ⟨z, point_injective M a ?_⟩
      rw [← hx.2, add_comm, point_add]
      rw [h.1, h'.1] at he
      exact he
    · intro σ
      obtain ⟨g, hg, he⟩ := h.2.2 σ
      apply (h.transport_iff hx hg he (hgal σ)).mp
      apply (DualRealization.mem_conj_iff hi.2.1 _ _).mpr
      simpa [mul_assoc] using h'.lift (D.D.le hg) he
  · rintro ⟨⟨z, hz⟩, hf⟩
    have ht : PairLift.RealizesParameter M a D.D x (mulPoint a (w • t)) := by
      refine ⟨hx.1, ?_, ?_, ?_⟩
      · rw [h.1]
        exact hx.2 t
      · intro b
        have hb : x⁻¹ * M.embed a b * x = point M a (w⁻¹ • (show T from addPoint a b)) := by
          have he := hx.inv.2 (addPoint a b)
          rw [inv_inv] at he
          exact he
        rw [hb]
        exact h.2.1 ⟨_, rfl⟩
      · intro σ
        obtain ⟨g, hg, he⟩ := h.2.2 σ
        exact ⟨g, (h.transport_iff hx hg he (hgal σ)).mpr (hf σ), he⟩
    have hu : PairLift.RealizesParameter M a D'.D 1 (mulPoint a u) := by
      refine ⟨L.dual.one_mem, by simpa using h'.1, fun b => ?_, fun σ => ?_⟩
      · simpa using h'.2.1 (show M.embed a b ∈ (M.embed a).range from ⟨b, rfl⟩)
      · simpa using h'.2.2 σ
    have he : toScDual a (mulPoint a (w • t)) = toScDual a (mulPoint a u) := by
      rw [hz]
      change toScDual a (mulPoint a u * mulPoint a ((centreInTorus hG a).hom z)) = _
      rw [map_mul, (centreInTorus_range hG a _).mp ⟨z, rfl⟩]
      exact mul_one (toScDual a (mulPoint a u))
    have hi := pairExtensionComparison M hG a D.D D'.D x 1 _ _ ht hu he
    rw [inv_one, one_mul] at hi
    exact hi

end Langlands.Stabilization.Geometric.Descent.Parameter
