import Langlands.Endoscopy.Weighted.ReferenceInertiaCup
import Langlands.Endoscopy.Weighted.SignedReflectionPoint
import Langlands.Endoscopy.Weighted.DiagramSimplePeriods
import Langlands.Endoscopy.Weighted.RootOrbitHilbert

/-! # Trivializing the geometric cochain on inertia -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal groupCohomology GroupScheme GroupScheme.GaloisPoint
set_option maxHeartbeats 1800000

variable {Γ N : Type} [Group Γ] [CommGroup N] [MulDistribMulAction Γ N]
  {ι₀ : H2 (Rep.ofMulDistribMulAction Γ N) →+ Additive ℂˣ}
  {A B : Type*} [CommGroup A] [CommGroup B] {Z : TorusComplex Γ A B} {x : (Γ → A) × B}

/-- A torus translation of the conjugator changes both components by
the same total boundary. -/
def WordFrame.translate (P : WordFrame Z x) (u : A) : WordFrame Z (x * Z.boundary u) where
  L := P.L
  σ := P.σ
  J := P.J
  J' := P.J'
  π := P.π
  j := P.j
  ad := P.ad
  inj := P.inj
  ad_inj := P.ad_inj
  θ := P.θ
  comm := P.comm
  diff := P.diff
  n := P.n
  m := P.m
  g := P.j u * P.g
  s := P.s
  action := P.action
  ratio g := (normalizerRatio_boundary _ _ _ _ _ _ _ _ (P.ratio g).symm (P.action g u)).symm
  point := by
    change P.ad (x.2 * Z.d u) = _
    rw [map_mul,P.diff,← mul_assoc,P.comm,P.point,map_mul P.π,map_mul P.θ,mul_inv_rev]
    group

namespace WordPair
variable (P : WordPair Γ N ι₀)

def translate (u : P.U) (h : P.X.regular (P.x * P.X.boundary u).1) : WordPair Γ N ι₀ :=
  { P with
    x := P.x * P.X.boundary u
    hx := shiftedCycle P.hx u h
    geom := P.geom.translate u }

theorem translate_scalar (u : P.U) (h : P.X.regular (P.x * P.X.boundary u).1) :
    (P.translate u h).scalar = P.scalar :=
  (P.E.pairing P.h₀ P.h₁ ι₀).change_left P.x P.z u P.hx P.hz (shiftedCycle P.hx u h)

end WordPair

namespace AbsoluteTorus
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [IsGalois L Ω]

private theorem solve (c : Gal(Ω/L) → Ωˣ) (hl : IsLocallyConstant c)
    (hm : ∀ g h, c (g * h) = c g * Units.map g.toMonoidHom (c h)) :
    ∃ a : Ωˣ, ∀ g : Gal(Ω/L), c g = a⁻¹ * Units.map g.toMonoidHom a := by
  let G := (Gm (Spec (CommRingCat.of L))).toGrp
  let e := Gm.affineUnitsEquiv (CommRingCat.of L) (CommAlgCat.of L Ω)
  let z := fun g => e.symm (c g)
  have hz (g h : Gal(Ω/L)) : z (g * h) = z g * conjugate L Ω G g (z h) := by
    apply e.injective
    rw [map_mul,gm_units_conjugate]
    simpa only [z,e,MulEquiv.apply_symm_apply] using hm g h
  have h1 : z 1 = 1 := by
    apply mul_left_cancel (a := z 1)
    simpa only [one_mul,conjugate_one,mul_one] using (hz 1 1).symm
  obtain ⟨E,hE,hsub⟩ := (krullTopology_mem_nhds_one_iff L Ω _).mp
    (((hl.comp e.symm).isOpen_fiber 1).mem_nhds h1)
  obtain ⟨b,hb⟩ := TorusH1.split_coboundary_of_finite G isSplitTorus_gm z hz
    ⟨E,hE,fun _ h => hsub h⟩
  refine ⟨e b,fun g => ?_⟩
  have he := congrArg e (hb g)
  rw [map_mul,map_inv,gm_units_conjugate] at he
  simpa only [z,e,MulEquiv.apply_symm_apply] using he

variable {I M T : Type} [AddCommGroup M] [AddCommGroup T] {Q : RootDatum I M T}
  {U : AbsoluteTorus Q Z Ωˣ} {b : Q.flip.Base} (q : U.Cover) (d : U.Weights b)
  (j : Gal(Ω/L) →* Γ)
  (ha : ∀ (g : Gal(Ω/L)) (k : b.support) t,
    Z.act₀ (j g) (U.coroot k.val t) = U.coroot k.val (Units.map g.toMonoidHom t))
include q ha

omit [IsGalois L Ω] in
theorem Weights.galois (g : Gal(Ω/L)) (k : b.support) (a : A) :
    d.weight k (Z.act₀ (j g) a) = Units.map g.toMonoidHom (d.weight k a) := by
  obtain ⟨t,rfl⟩ := q.simple_surjective b a
  have he : Z.act₀ (j g) (U.simpleProduct b t) =
      U.simpleProduct b (fun i => Units.map g.toMonoidHom (t i)) := by
    rw [simpleProduct_apply,simpleProduct_apply,map_prod]
    exact Finset.prod_congr rfl fun i _ => ha g i _
  rw [he,d.coordinate,d.coordinate]

include d in
/-- Apply Hilbert 90 on simple weight coordinates and translate by the
inverse of the simultaneous solution. -/
theorem inertia_shift (hx : Z.IsCycle x) (hl : IsLocallyConstant (x.1 ∘ j)) :
    ∃ u, ∀ g : Gal(Ω/L), (x * Z.boundary u).1 (j g) = 1 := by
  have h (k : b.support) (g h : Gal(Ω/L)) : d.weight k (x.1 (j (g * h))) =
      d.weight k (x.1 (j g)) * Units.map g.toMonoidHom (d.weight k (x.1 (j h))) := by
    rw [map_mul,hx.2.1,map_mul,d.galois q j ha]
  choose t ht using fun k => solve (d.weight k ∘ x.1 ∘ j) (hl.comp (d.weight k)) (h k)
  refine ⟨(U.simpleProduct b t)⁻¹,fun g => ?_⟩
  have he : x.1 (j g) = (U.simpleProduct b t)⁻¹ * Z.act₀ (j g) (U.simpleProduct b t) := by
    obtain ⟨v,hv⟩ := q.simple_surjective b (x.1 (j g))
    obtain ⟨w,hw⟩ := q.simple_surjective b ((U.simpleProduct b t)⁻¹ * Z.act₀ (j g) (U.simpleProduct b t))
    rw [← hv,← hw]
    apply congrArg (U.simpleProduct b)
    funext k
    rw [← d.coordinate v k,← d.coordinate w k,hv,hw,map_mul,map_inv,d.galois q j ha,d.coordinate]
    exact ht k g
  change x.1 (j g) * (((U.simpleProduct b t)⁻¹)⁻¹ * Z.act₀ (j g) (U.simpleProduct b t)⁻¹) = 1
  rw [he,inv_inv,map_inv,mul_comm (U.simpleProduct b t)⁻¹,← mul_assoc,
    mul_assoc _ (U.simpleProduct b t)⁻¹,inv_mul_cancel,mul_one,mul_inv_cancel]

end AbsoluteTorus
end Langlands.Endoscopy.Weighted.WeylCup
