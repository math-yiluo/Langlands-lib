import Langlands.Stabilization.Descent.DescentNeutral
import Langlands.GroupScheme.IdentityComponent.Transport

/-! # Proof of the fixed-coset criterion for the positive component factor -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients TwistedElliptic DescentReciprocal
open GeometricCoefficients.System.Parameters
attribute [local instance] Input.fullGroupSmooth Input.fullGroupAffine

universe u

namespace DescentNeutral

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
  (a : A.Point)

private theorem fixedTest :
    Nat.card (Input.FixedXi (A := A) a) = 1 ↔ Test (A := A) a := by
  let Z := Input.fullGroup (A := A) a
  let H := DescentXi.connected (A := A) a
  let q : Geom Z → Geom Z ⧸ H := QuotientGroup.mk
  have stable (g h : Geom Z) (he : q g = q h) (σ : Gal F) :
      q (σ • g) = q (σ • h) := by
    have hmem : g⁻¹ * h ∈ H := QuotientGroup.eq.mp he
    obtain ⟨x, hx⟩ := hmem
    let y : Geom (identityComponent Z) := x
    change GaloisH1.onPoints (identityComponentι Z) y = _ at hx
    apply QuotientGroup.eq.mpr
    refine ⟨_, (GaloisH1.onPoints_smul (identityComponentι Z) σ y).trans ?_⟩
    rw [hx, smul_mul', smul_inv']
  have fixed (g : Geom Z) (h : ∀ σ : Gal F, q (σ • g) = q g) :
      ∃ c : Input.FixedXi (A := A) a, c.val = q g :=
    ⟨⟨q g, fun y hy σ => (stable y g hy σ).trans (h σ)⟩, rfl⟩
  obtain ⟨e, he⟩ := fixed 1 (fun σ => by rw [smul_one])
  have neutral (g : Geom Z) : q 1 = q g ↔ g ∈ H := by
    change (QuotientGroup.mk (1 : Geom Z) : Geom Z ⧸ H) = QuotientGroup.mk g ↔ _
    rw [QuotientGroup.eq, inv_one, one_mul]
  constructor
  · intro hm g hg
    obtain ⟨c, hc⟩ := fixed g fun σ => (QuotientGroup.eq.mpr (hg σ)).symm
    apply (neutral g).mp
    exact he.symm.trans ((congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp hm).1.elim e c)).trans hc)
  · intro h
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨e, fun c => Subtype.ext ?_⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective c.val
    have hmem : g ∈ H := h g fun σ =>
      QuotientGroup.eq.mp (hg.trans (c.property g hg σ).symm)
    exact hg.symm.trans (((neutral g).mpr hmem).symm.trans he.symm)

private theorem connectedTest
    (hc : ConnectedSpace (Input.fullGroup (A := A) a).X.left) : Test (A := A) a := by
  let Z := Input.fullGroup (A := A) a
  let e := IdentityComponent.connectedIso Z
  intro g _
  refine ⟨GaloisH1.onPoints e.inv g, ?_⟩
  change (g ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = g
  rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

variable {S : System.{u} F V} (P : S.Parameters) (R : P.Places) (D : P.Centralizers)

private theorem restore (hp : ParameterPlacesStatement.{u}) (hr : P.RootComparison R)
    (h : P.VII32Statement R D) (i : S.I) (x : (P.data i).Param) (hx : (R i).Good x) :
    P.expansion R D i x = P.AE i x := by
  have ht : P.transferred i (fun j => P.descended R D (S.child i j)) x =
      P.transferred i (fun j => P.SA (S.child i j)) x := by
    apply Finset.sum_congr rfl
    intro j _
    unfold term
    apply congrArg
    apply finsum_mem_congr rfl
    intro y hy
    change (P.norm i j).onStab y = x at hy
    have hgood := hp F V S P R hr i j y (hy.symm ▸ hx)
    exact (h (S.child i j) y hgood).symm
  rw [System.Parameters.expansion, AE, Pi.add_apply, Pi.add_apply, ht]
  split
  · next hi => rw [h ⟨i, hi⟩ x hx]
  · rfl

end DescentNeutral

open DescentNeutral

theorem descentNeutral : DescentNeutralStatement.{u} := by
  constructor
  · intro F _ _ V A a
    exact ⟨fixedTest (A := A) a, connectedTest (A := A) a⟩
  intro hrec hout hroot hp hd F _ _ V S P R D L hc hs he
  have hr := (hroot P R L hc).1
  have h32 : P.VII32Statement R D ↔ OnSupport P R D := by
    constructor
    · intro h i x hx hn
      apply (fixedTest (A := S.input i.val) (D i x).epsilon).mp
      exact ((hrec.1 P R D i x).2.mp ((hs i x hx).symm.trans (h i x hx))).resolve_right hn
    · intro h i x hx
      rw [hs i x hx]
      apply (hrec.1 P R D i x).2.mpr
      by_cases hz : P.descended R D i x = 0
      · exact .inr hz
      exact .inl ((fixedTest (A := S.input i.val) (D i x).epsilon).mpr (h i x hx hz))
  have h33 : P.VII33Statement R D ↔ P.VII32Statement R D := by
    refine ⟨fun h => (hd.2 F V S P R D hr (hout.2.2 S).1 h).1, ?_⟩
    intro h i x hx hn
    exact (he i x hx hn).symm.trans (restore P R D hp hr h i x hx).symm
  refine ⟨h32, h33, fun h => ?_⟩
  have hm := h32.mpr fun i x hx hn =>
    connectedTest (A := S.input i.val) (D i x).epsilon (h i x hx hn)
  exact ⟨hm, h33.mpr hm⟩

end Langlands.Stabilization.Descent
