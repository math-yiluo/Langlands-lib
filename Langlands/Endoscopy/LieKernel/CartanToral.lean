import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof
import Langlands.Endoscopy.LieKernel.CartansProof
import Langlands.GroupScheme.Lie.ElementCentralizerTorus
import Langlands.GroupScheme.Lie.SubgroupTangent
import Langlands.GroupScheme.Lie.AbelianLieReductiveTorus

/-! # The torus of a regular point fixes its Lie centralizer -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry MulAction
open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.RationalLie
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie

universe u

namespace Langlands.Endoscopy.LieKernel.CartanToral

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- A vector commuting with `x` lies in the image of the differential of any subgroup
representing the centralizer of `x`. -/
theorem mem_range_targetMapLinear {x : Space G} {T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.X.hom] (t : T ⟶ G)
    (he : (Lie.elementCentralizer G x.toMul).IsRepresentedBy t) {v : Space G}
    (hv : ⁅x, v⁆ = 0) : v ∈ LinearMap.range (Lie.targetMapLinear t F) := by
  rw [← SubgroupFunctor.lie_eq_range _ F t he]
  exact Lie.mem_elementCentralizerLie_of_lie_eq_zero G x v hv

/-- The torus of a regular point fixes every vector of its Cartan subalgebra. -/
theorem torus_le {x v : Space G} (hx : Regular G x) (hv : v ∈ Cartan G x) :
    torus G x ≤ torus G v := by
  obtain ⟨_, S, t, ht, he⟩ := hx
  have : IsAffineHom S.toGrp.X.hom := ht.2.1.isAffineHom
  obtain ⟨w, rfl⟩ := mem_range_targetMapLinear t he (LinearMap.mem_ker.1 hv)
  rw [CartansProof.torus_eq_range he, torus, stabilizer_eq_elementCentralizer G]
  exact Lie.range_le_elementCentralizer_target t w.toMul _

/-- A rational point carrying `x` and its inverse carrying `x` into the Cartan
subalgebra of the regular point `x` normalizes the torus of `x`. -/
theorem mem_normalizer {x : Space G} (hx : Regular G x) {g : rationalPoints G}
    (h1 : g • x ∈ Cartan G x) (h2 : g⁻¹ • x ∈ Cartan G x) :
    g ∈ Subgroup.normalizer (torus G x : Set (rationalPoints G)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro t
  constructor
  · intro ht
    have ht' : t • g⁻¹ • x = g⁻¹ • x := torus_le hx h2 ht
    change (g * t * g⁻¹) • x = x
    rw [mul_smul, mul_smul, ht', smul_inv_smul]
  · intro ht
    have ht' : (g * t * g⁻¹) • g • x = g • x := torus_le hx h1 ht
    change t • x = x
    rw [mul_smul, mul_smul, inv_smul_smul] at ht'
    exact smul_left_cancel g ht'

section Local

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The Cartan subalgebra of a regular point is abelian. -/
theorem lie_eq_zero [CharZero F] {x v w : Space G} (hx : Regular G x) (hv : v ∈ Cartan G x)
    (hw : w ∈ Cartan G x) : ⁅v, w⁆ = 0 :=
  OrbitMeasuresProof.mem_cartan.1 (OrbitMeasuresProof.cartan_le hx (torus_le hx hv) hw)

omit [LocallyOfFiniteType G.X.hom] in
/-- The normalizer of the torus of a regular point is covered by finitely many
translates of the torus. -/
theorem exists_finset (hG : IsConnectedReductive G) {x : Space G} (hx : Regular G x) :
    ∃ E : Finset (rationalPoints G),
      ∀ g ∈ Subgroup.normalizer (torus G x : Set (rationalPoints G)),
        ∃ e ∈ E, e⁻¹ * g ∈ torus G x := by
  classical
  obtain ⟨_, S, t, ht, he⟩ := hx
  have hfin := CartansProof.finite_weyl hG ht
  rw [← CartansProof.torus_eq_range he] at hfin
  set N := Subgroup.normalizer (torus G x : Set (rationalPoints G))
  let P := (torus G x).subgroupOf N
  have : Fintype (Quotient (QuotientGroup.rightRel P)) := Fintype.ofFinite _
  refine ⟨Finset.univ.image (fun q : Quotient (QuotientGroup.rightRel P) =>
    ((Quotient.out q : N) : rationalPoints G)), ?_⟩
  intro g hg
  let q : Quotient (QuotientGroup.rightRel P) := Quotient.mk _ ⟨g, hg⟩
  refine ⟨((Quotient.out q : N) : rationalPoints G), Finset.mem_image_of_mem _ (Finset.mem_univ _),
    ?_⟩
  have hr : QuotientGroup.rightRel P (Quotient.out q) ⟨g, hg⟩ := Quotient.mk_out _
  rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf] at hr
  set e : N := Quotient.out q
  have he' : (e : rationalPoints G)⁻¹ ∈ N := N.inv_mem e.2
  have hr' : g * (e : rationalPoints G)⁻¹ ∈ torus G x := hr
  have key := (Subgroup.mem_normalizer_iff.mp he' (g * (e : rationalPoints G)⁻¹)).mp hr'
  have hc : (e : rationalPoints G)⁻¹ * (g * (e : rationalPoints G)⁻¹) *
      (e : rationalPoints G)⁻¹⁻¹ = (e : rationalPoints G)⁻¹ * g := by group
  rw [hc] at key
  exact key

end Local

end Langlands.Endoscopy.LieKernel.CartanToral
