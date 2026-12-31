import Langlands.Endoscopy.Weighted.UnramifiedIntegralOrbit
import Langlands.Endoscopy.Weighted.UnramifiedOrbitModel
import Langlands.Endoscopy.Weighted.HenselianFixedCosetTorus
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Descent.GaloisConjugateDifferential
import Langlands.GroupScheme.Rational.ConjugateSection
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Torus.FrobeniusConjugate

/-! # Transporting the centralizer to a rational endpoint -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Nonstandard SimultaneousTransfer StableOrbit RationalLie GeometricLie
open GroupScheme.GaloisPointComparison LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie ENNReal
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2500


section BaseChange
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (j : T.toGrp ⟶ G)
local notation "β" => algebraBaseMap F K
local notation "B" => GroupScheme.baseChange (β)
local notation "G₀" => baseChanged F K G

namespace RationalLie.IntegralTransport

private theorem inner_trivial {S : Scheme.{u}} (A : GroupScheme S)
    (hc : ∀ (V : Over S) (a b : V ⟶ A.X), Commute a b) (t : Over.mk (𝟙 S) ⟶ A.X) :
    (A.innerIso t).hom = 𝟙 _ := by
  apply hom_ext_points
  intro V w
  change w ≫ (A.innerIso t).hom.hom.hom = w ≫ 𝟙 A.X
  rw [comp_innerIso_hom, Category.comp_id, (hc _ _ w).eq, mul_inv_cancel_right]

private theorem central_conj (δ : rationalPoints G₀)
    (ht : δ ∈ (rationalPoints.map ((B).map j)).range) :
    (B).map j ≫ ((G₀).innerIso δ).hom = (B).map j := by
  obtain ⟨t, ht⟩ := ht
  rw [← ht, rationalPoints.map_apply, ← innerIso_hom_comp]
  let T₀ := (CommGroupScheme.baseChange (β)).obj T
  have hcomm (V : Over (Spec (CommRingCat.of K))) (a b : V ⟶ T₀.X) : Commute a b :=
    Commute.all _ _
  rw [inner_trivial ((B).obj T.toGrp) hcomm t, Category.id_comp]

private theorem fixed_inner {V W : Scheme.{u}} (b : V ⟶ W) (a : V ⟶ V) (ha : a ≫ b = b)
    {H D : GroupScheme W} (j : H ⟶ D)
    (g z : Over.mk (𝟙 V) ⟶ ((GroupScheme.baseChange b).obj D).X)
    (he : descentBasePoint b a ha D g = g * z)
    (hz : (GroupScheme.baseChange b).map j ≫ (((GroupScheme.baseChange b).obj D).innerIso z).hom =
      (GroupScheme.baseChange b).map j) :
    descentConjugate b a ha ((GroupScheme.baseChange b).map j ≫
      (((GroupScheme.baseChange b).obj D).innerIso g).hom) =
      (GroupScheme.baseChange b).map j ≫ (((GroupScheme.baseChange b).obj D).innerIso g).hom := by
  apply (descentConjugate_eq_iff _ _ _ _).mpr
  rw [descent_conjugate_inclusion, he, descentBaseChangeIso_naturality, innerIso_mul_hom,
    Category.assoc, ← Category.assoc ((GroupScheme.baseChange b).map j), hz]

private theorem action_inverse (d : rationalPoints G₀) (σ : Gal(K/F)) :
    rationalConjugate F K G σ d⁻¹ = d⁻¹ * (d * (rationalConjugate F K G σ d)⁻¹) := by
  rw [map_inv, inv_mul_cancel_left]

private theorem section_action (d : rationalPoints G₀) (σ : Gal(K/F)) :
    descentBasePoint (β) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) G d =
      rationalConjugate F K G σ d := by
  symm
  apply rationalConjugate_eq_of_fst
  exact descentBasePoint_fst _ _ _ _ _

private theorem fixed_inclusion (d : rationalPoints G₀) (σ : Gal(K/F))
    (ht : d * (rationalConjugate F K G σ d)⁻¹ ∈ (rationalPoints.map ((B).map j)).range) :
    descentConjugate (β) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
      (G := T.toGrp) (H := G) ((B).map j ≫ ((G₀).innerIso d⁻¹).hom) =
        (B).map j ≫ ((G₀).innerIso d⁻¹).hom := by
  let δ := d * (rationalConjugate F K G σ d)⁻¹
  have hδ := central_conj j δ ht
  have he := action_inverse d σ
  have hc := section_action d⁻¹ σ
  exact fixed_inner _ _ _ j d⁻¹ δ (hc.trans he) hδ

end RationalLie.IntegralTransport
end BaseChange

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "L" => inertiaFixedField F

namespace RationalLie
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {M : IntegralModel ↥𝒪[F] F G}
    {T S : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine S.X.left]
    {x y : Space G}
    (j : T.toGrp ⟶ G) (hj : (Lie.elementCentralizer G y.toMul).IsRepresentedBy j)
    (i : S.toGrp ⟶ G) (hi : (Lie.elementCentralizer G x.toMul).IsRepresentedBy i)

local notation "β" => algebraBaseMap F (L)
local notation "B" => GroupScheme.baseChange (β)
local notation "G₀" => baseChanged F (L) G
private local instance affine : IsAffineHom (G₀).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F (L))))

namespace IntegralTransport

open private conjugated_rep from Langlands.Endoscopy.Weighted.UnramifiedOrbitModel

include hj hi in
/-- The identification of two represented stabilizers by conjugation descends over `F`. -/
theorem exists_stabilizerIso {d : rationalPoints (G₀)} (hd : IntegralTransport M y x d) :
    ∃ a : T.toGrp ≅ S.toGrp,
      (B).map a.hom ≫ (B).map i = (B).map j ≫ ((G₀).innerIso d⁻¹).hom := by
  have hx := Lie.elementCentralizer_isRepresentedBy_baseChange (K := L) x.toMul i hi
  have hy := Lie.elementCentralizer_isRepresentedBy_baseChange (K := L) y.toMul j hj
  have hc := conjugated_rep ((B).map j) (extend (L) y) hy d⁻¹
  rw [← hd.action, inv_smul_smul] at hc
  let e := hc.isoOfIsRepresentedBy hx
  have he : e.hom ≫ (B).map i = (B).map j ≫ ((G₀).innerIso d⁻¹).hom :=
    hc.isoOfIsRepresentedBy_hom_comp hx
  have hf (σ : Gal((L)/F)) : descentConjugate (β) (galoisBaseMap F (L) σ)
      (galoisBaseMap_over F (L) σ) e.hom = e.hom := by
    apply hx.hom_ext
    have ht := hd.stabilizes σ
    rw [unramified_stabilizer j hj] at ht
    have h := fixed_inclusion j d σ ht
    rw [← he, descentConjugate_comp, descentConjugate_baseChange] at h
    exact h
  have hh (σ : Gal((L)/F)) := (descentConjugate_eq_iff _ _ _ e.hom).mp (hf σ)
  exact ⟨Descent.GaloisHom.iso e.hom hh, by rw [Descent.GaloisHom.baseChange_iso_hom, he]⟩

end IntegralTransport
end RationalLie

namespace LocalLieFamily
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    {U : LocalLieFamily C e} {b : RegularParameter π ρ S}
    {c : LeviClasses (U.y b)} {N : C.ToralModel}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    (j : T.toGrp ⟶ C.M) (hj : (Lie.elementCentralizer C.M (U.y b).toMul).IsRepresentedBy j)
    {d : rationalPoints (GaloisPointComparison.baseChanged F (inertiaFixedField F) C.M)}
    (hd : IntegralTransport N.levi (U.y b) (U.baseEndpoint b c) d)
    (R : U.StabilizerTorus b c)

namespace StabilizerTorus

private local instance affineSource : IsAffine R.T.X.left := by
  have : IsClosedImmersion R.j.hom.hom.left := R.maximal.2.1
  exact isAffine_of_isAffineHom R.j.hom.hom.left

/-- Use the distinguished centralizer as the source of the endpoint embedding. -/
def transported : U.StabilizerTorus b c :=
  let a := (hd.exists_stabilizerIso j hj R.j R.centralizes).choose
  { T := T
    j := a.hom ≫ R.j
    maximal := IsMaximalTorus.iso_comp (T' := T) a R.maximal
    centralizes := SubgroupFunctor.IsRepresentedBy.iso_hom_comp a R.centralizes }

local notation "B" => GroupScheme.baseChange (baseMap F (L))

theorem transported_translations (hT : IsTorus T.toGrp) (l : TorusOrders.Parameters T) :
    transportedTranslations (rationalExtend F (L) C.M) d (R.transported j hj hd).translations l =
      rationalPoints.map ((B).map j)
        (rationalExtend F (L) T.toGrp (TorusOrders.representative T hT l)) := by
  let z := TorusOrders.representative T hT l
  let a := (hd.exists_stabilizerIso j hj R.j R.centralizes).choose
  have ha : (B).map a.hom ≫ (B).map R.j =
      (B).map j ≫ ((baseChanged F (L) C.M).innerIso d⁻¹).hom :=
    (hd.exists_stabilizerIso j hj R.j R.centralizes).choose_spec
  change MulAut.conj d (rationalExtend F (L) C.M (rationalPoints.map (a.hom ≫ R.j) z)) = _
  rw [GaloisPointComparison.rationalExtend_map, Functor.map_comp, ha,
    rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
  let v := rationalPoints.map ((B).map j) (rationalExtend F (L) T.toGrp z)
  change d * (d⁻¹ * v * (d⁻¹)⁻¹) * d⁻¹ = v
  group

end StabilizerTorus
end LocalLieFamily
end Langlands.Endoscopy.Weighted
