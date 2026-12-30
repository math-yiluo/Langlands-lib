import Langlands.Stabilization.Geometric.Descent.ParameterExtension
import Langlands.Stabilization.Geometric.Descent.ParameterCocycle

/-! # The image criterion on a common elliptic torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois Langlands.ProfiniteCohomology
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.KottwitzBoundaryProof

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {a : Choice F G} {M : DualModel F G L}
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- Every lift acting on the torus as prescribed lies in the extension.
The difference from a specified lift centralizes the full torus. -/
theorem Realizes.lift {t : TorusPoints a} {D : GaloisEllipticDatum F L}
    (h : Realizes a M t D) {σ : Γ} {g : ComplexGL L.n} (hg : (g, σ) ∈ L.group)
    (he : ∀ z, g * M.embed a z * g⁻¹ = M.embed a (PairLift.act a σ z)) :
    (g, σ) ∈ D.D.group := by
  obtain ⟨u, hu, hu'⟩ := h.2.2 σ
  have hm : u⁻¹ * g ∈ (M.embed a).range := by
    rw [← (M.isDual a).2.2.2.1]
    refine ⟨?_, Subgroup.mem_centralizer_iff.mpr ?_⟩
    · change (u⁻¹ * g, (1 : Γ)) ∈ L.group
      simpa using L.group.mul_mem (L.group.inv_mem (D.D.le hu)) hg
    · rintro _ ⟨z, rfl⟩
      have hz := (hu' z).trans (he z).symm
      calc
        _ = u⁻¹ * (u * M.embed a z * u⁻¹) * g := by group
        _ = _ := by rw [hz]; group
  have hd : (u⁻¹ * g, (1 : Γ)) ∈ D.D.group := h.2.1 hm
  simpa using D.D.group.mul_mem hu hd

/-- A datum in common torus coordinates has a uniquely determined subgroup. -/
theorem Realizes.group_eq {t : TorusPoints a} {D D' : GaloisEllipticDatum F L}
    (h : Realizes a M t D) (h' : Realizes a M t D') : D.D.group = D'.D.group := by
  have he : D.D.dual = D'.D.dual := by
    apply SetLike.coe_injective
    exact D.D.dual_eq.trans (by rw [h.1, ← h'.1]; exact D'.D.dual_eq.symm)
  ext ⟨x, σ⟩
  obtain ⟨g, hg, hg'⟩ := h.2.2 σ
  have hg₂ := h'.lift (D.D.le hg) hg'
  constructor
  · intro hx
    have hm : g⁻¹ * x ∈ D'.D.dual := he ▸ ExtensionDatum.inv_mul_mem_dual hg hx rfl
    have hi : (g⁻¹ * x, (1 : Γ)) ∈ D'.D.group := hm
    simpa using D'.D.group.mul_mem hg₂ hi
  · intro hx
    have hm : g⁻¹ * x ∈ D.D.dual := he.symm ▸ ExtensionDatum.inv_mul_mem_dual hg₂ hx rfl
    have hi : (g⁻¹ * x, (1 : Γ)) ∈ D.D.group := hm
    simpa using D.D.group.mul_mem hg hi

attribute [local instance] torus_smooth

namespace EllipticPresentation

variable {x : rationalPoints G} (E : EllipticPresentation x)
  (hi : (G.pointCentralizer x).IsRepresentedBy i)
  (hI : IsConnectedReductive I) (hG : IsConnectedReductive G)

theorem ambient_iff_realizes (M : DualModel F G L) (t : TorusPoints E.choice) :
    WeylData.AmbientCondition (dualCentreMap hI hG i) (E.descendantInTorus hi hI) t ↔
      ∃ D : GaloisEllipticDatum F L, Realizes E.choice M t D := by
  rw [realizes_iff hG E.choice M E.elliptic]
  unfold WeylData.AmbientCondition
  simp only [descendantInTorus_comp]
  rfl

end EllipticPresentation

namespace WeylData

variable {x : rationalPoints G} {E : EllipticPresentation x}
  {hi : (G.pointCentralizer x).IsRepresentedBy i} {hI : IsConnectedReductive I}
  {W : Type} [Group W] [DistribMulAction W (centreRep (Elliptic.torusAction E.choice))]
  (P : WeylData (E.descendantInTorus hi hI) W)

/-- A point in the inverse image with the dual datum and torus lifts retained. -/
structure Realization (M : DualModel F G L) where
  t : TorusPoints E.choice
  fibre : ∃ b, t = P.s + (E.descendantInTorus hi hI).hom b
  datum : GaloisEllipticDatum F L
  realizes : Realizes E.choice M t datum

variable (hG : IsConnectedReductive G) (M : DualModel F G L)
local notation "f" => dualCentreMap hI hG i

def toPoint (r : P.Realization M) : P.Points f :=
  ⟨r.t, r.fibre, (E.ambient_iff_realizes hi hI hG M r.t).mpr ⟨r.datum, r.realizes⟩⟩

theorem toPoint_surjective : Function.Surjective (P.toPoint hG M) := by
  intro t
  obtain ⟨D, hD⟩ := (E.ambient_iff_realizes hi hI hG M t.val).mp t.property.2
  exact ⟨⟨t.val, t.property.1, D, hD⟩, Subtype.ext rfl⟩

/-- Existence of the ambient elliptic datum is detected by the class in
 degree one. The torus of the descendant and its inclusion are fixed. -/
theorem realization_nonempty : Nonempty (P.Realization M) ↔
    ∃ z ∈ shaOne (dualCentreRep hG), coeffMap f 1 z =
      cohomologyπ (dualCentreRep hI) 1 P.cocycle := by
  refine Iff.trans ?_ (P.points_nonempty f)
  exact ⟨Nonempty.map (P.toPoint hG M), fun ⟨t⟩ =>
    let ⟨r, _⟩ := P.toPoint_surjective hG M t
    ⟨r⟩⟩

/-- Projection of realized data onto the fibre used in the twist sum. -/
def parameter (r : P.Realization M) : P.Fibre f P.cocycle :=
  P.classOf f (P.toPoint hG M r)

theorem parameter_surjective : Function.Surjective (P.parameter hG M) :=
  (P.classOf_surjective f).comp (P.toPoint_surjective hG M)

theorem parameter_eq_iff (r u : P.Realization M) :
    P.parameter hG M u = P.parameter hG M r ↔
      ∃ w ∈ P.rational, ∃ z, w • (show centreRep (Elliptic.torusAction E.choice) from r.t) =
        (show centreRep (Elliptic.torusAction E.choice) from u.t) +
          (centreInTorus hG E.choice).hom z := by
  unfold parameter
  rw [P.classOf_eq]
  simp only [toPoint, EllipticPresentation.descendantInTorus_comp]

end WeylData

end Langlands.Stabilization.Geometric.Descent.Parameter
