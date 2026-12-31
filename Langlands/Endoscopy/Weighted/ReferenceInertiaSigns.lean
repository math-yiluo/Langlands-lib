import Langlands.Endoscopy.Weighted.ReferenceModelCoordinates
import Langlands.Endoscopy.Weighted.DiagramFixedSubtorusProof
import Langlands.GroupScheme.Torus.SplitPartGaloisCharacter
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Langlands.GroupScheme.Torus.CocharacterDatum
import Langlands.GroupScheme.Reductive.AbsoluteStarAction

/-! # Detecting the dual permutation by signs on the pinned geometric torus -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Classical MatrixGroups
namespace Langlands.Endoscopy.Weighted.WeylCup.WordPair
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois.Separable
open Principal groupCohomology IsWeilProjection AbsoluteTorus
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace IntegralChart
open EquivariantCharacterValueDescent
local notation "U₀" => inertiaFixedField F
local notation "ST" L:arg S:arg => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F L)) S

omit [CharZero F] in
private theorem fixed_character {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (hS : IsSplitTorus (ST U₀ S).toGrp) (σ : Gal(Ω/F)) (hσ : σ ∈ separableInertia F)
    (χ : characterLattice (ST Ω S)) : characterLattice.galoisRepresentation F Ω S σ χ = χ := by
  have hres : σ.restrictNormal U₀ = 1 := by
    apply AlgEquiv.ext
    intro x
    apply (algebraMap U₀ Ω).injective
    rw [AlgEquiv.restrictNormal_commutes]
    exact (mem_inertiaFixedField_iff F _).mp x.property σ hσ
  let e := characterTowerEquiv F U₀ Ω S
  obtain ⟨a,ha⟩ := (hS.characterLattice_baseChange_bijective (algebraBaseMap U₀ Ω)
    (ST U₀ S)).surjective (e χ)
  have he := congrArg e.symm ha
  rw [LinearEquiv.symm_apply_apply] at he
  rw [← he, ← characterLattice.towerExtension_restrictNormal (T := S) σ a,
    hres,map_one,Module.End.one_apply]

omit [CharZero F] in
private theorem involution {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus S.toGrp) (hS : IsSplitTorus (baseChanged F (inertiaFixedField F) S.toGrp))
    (σ : Gal(Ω/F)) (hσ : σ ∈ separableInertia F) (x : affinePoints S.toGrp 𝔸)
    (hx : x * x = 1) : σ • x = x := by
  have hs := GaloisPinningData.isSplitTorus_separableClosure S hT
  let e := Lie.affineBaseChangeEquiv F Ω S.toGrp Ω
  obtain ⟨y,rfl⟩ := e.surjective x
  have hy : y * y = 1 := e.injective (by rw [map_mul,map_one,hx])
  have he : inverseConjugate F Ω S σ y = y := by
    apply eq_of_characterValue_eq (k := F) (L := Ω) (T := S) hs
    intro χ
    have hc := fixed_character (S := S) hS σ hσ χ
    apply Units.ext
    rw [characterValue_inverseConjugate,hc]
    have hv : (Lie.characterValue χ y : Ω) ^ 2 = 1 := by
      rw [sq,← Units.val_mul,← CocharacterDatum.characterValue_mul,hy,
        CocharacterDatum.characterValue_one,Units.val_one]
    rcases sq_eq_one_iff.mp hv with h|h <;> simp [h]
  have hh : σ⁻¹ • e y = e y := (affineBaseChangeEquiv_inverseConjugate F Ω S σ y).symm.trans
    (congrArg e he)
  exact ((inv_smul_eq_iff).mp hh).symm

omit [CharZero F] in
/-- Inertia fixes all geometric points of order dividing two of a maximal
 torus extending to a reductive model. -/
theorem ExtendsTorus.fixed_sign {H : GroupScheme (Spec (CommRingCat.of F))}
    {L : IntegralModel ↥𝒪[F] F H} {U : Subgroup (H.affinePoints 𝔸)} (h : ExtendsTorus L U)
    (σ : Gal(Ω/F)) (hσ : σ ∈ separableInertia F) {x : H.affinePoints 𝔸} (hu : x ∈ U)
    (hx : x * x = 1) : σ • x = x := by
  obtain ⟨S,t,N,ht,hn,_,rfl⟩ := h
  obtain ⟨y,rfl⟩ := hu
  have : IsClosedImmersion t.hom.hom.left := ht.2.1
  have : Mono t.hom.hom := Over.mono_of_mono_left _
  have hy : y * y = 1 := by
    apply (cancel_mono t.hom.hom).mp
    change affinePointsTarget S.toGrp t 𝔸 (y * y) = affinePointsTarget S.toGrp t 𝔸 1
    rw [map_mul,map_one,hx]
  have hf := involution ht.1 (DiagramFixedSubtorusProof.split_unramified N hn) σ hσ y hy
  have hg : affinePointsTarget S.toGrp t 𝔸 (σ • y) = σ • affinePointsTarget S.toGrp t 𝔸 y := by
    change (_ ≫ y) ≫ t.hom.hom = _ ≫ y ≫ t.hom.hom
    rw [Category.assoc]
  rw [← hg,hf]

end IntegralChart

variable {T : Type} [CommGroup T] {w : T →* ℂˣ}
  {χ : w.ker →* (SeparableClosure F)ˣ →* (SeparableClosure F)ˣ}
  {I M N : Type} [AddCommGroup M] [AddCommGroup N]
  {Q : RootDatum I M N} {W : Type} [Group W] [MulDistribMulAction W (SeparableClosure F)ˣ]
  {ι₀ : H2 (Rep.ofMulDistribMulAction W (SeparableClosure F)ˣ) →+ Additive ℂˣ}
  {P : WordPair.{0,0,0,0,0,0,0,0,0,0} W (SeparableClosure F)ˣ ι₀}
  {p : W →* Gal(SeparableClosure F/F)} {C : PeriodChart Q P.E χ} {b : Q.Base}

/-- The geometric and complex pinnings have the same permutation on
simple roots. On the geometric side only the coroot signs are needed. -/
structure PairedSigns (C : PeriodChart Q P.E χ) (b : Q.Base)
    (r : b.support → SL(2,ℂ) →* P.dual.J) : Prop where
  generate : Subgroup.closure (Set.range (fun x : b.support × SL(2,ℂ) => r x.1 x.2)) = ⊤
  pinned : ∀ w (i : b.support), ∃ j : b.support,
    P.geom.σ w • P.geom.j (C.geo.coroot i.val (-1)) = P.geom.j (C.geo.coroot j.val (-1)) ∧
    ∀ (a d : Fin 2) (h : a ≠ d) (z : ℂ),
      P.dual.σ w • r i (Matrix.SpecialLinearGroup.transvection h z) =
        r j (Matrix.SpecialLinearGroup.transvection h z)

namespace PairedSigns
variable {r : b.support → Matrix.SpecialLinearGroup (Fin 2) ℂ →* P.dual.J}
  (s : PairedSigns C b r) (d : IsWeilProjection p) {A : IntegralChart C b} (B : A.Model p)
  (u : C.geo.Weights b.flip)

include B u in
theorem index_eq (w : W) (hw : p w ∈ separableInertia F) (i j : b.support)
    (he : P.geom.σ w • P.geom.j (C.geo.coroot i.val (-1)) = P.geom.j (C.geo.coroot j.val (-1))) :
    i = j := by
  have hv : B.e (P.geom.j (C.geo.coroot i.val (-1))) ∈ (B.e.toMonoidHom.comp P.geom.j).range :=
    ⟨_,rfl⟩
  have hx := B.pinned.fixed_sign _ hw hv (by
    rw [← map_mul,← map_mul,← map_mul,neg_one_mul,neg_neg,map_one,map_one,map_one])
  rw [← B.action,he] at hx
  have h := congrArg (u.weight i) (P.geom.inj (B.e.injective hx))
  by_contra hne
  have hji : (j : b.flip.support) ≠ (i : b.flip.support) := Ne.symm hne
  rw [u.pair i j,u.pair i i,ite_eq_right hji,ite_eq_left rfl] at h
  have hh : (1 : Ω) = -1 := congrArg Units.val h
  norm_num at hh

/-- The dual generators are fixed by inertia. Equivariance on the covering
 torus supplies the remaining input of `DualInertia`. -/
def dualInertia (q : C.dual.Cover) (hq : q.Equivariant) : DualInertia d C b where
  cover := q
  equiv g k t := hq g _
  right := r
  generate := s.generate
  dual w hw i := by
    obtain ⟨j,hj,ht⟩ := s.pinned w i
    have hm : p w ∈ separableInertia F := by
      obtain ⟨g,rfl⟩ := (d.range w).mp hw
      rw [d.projected,← fixingSubgroup_inertiaFixedField,IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact g.commutes ⟨x,hx⟩
    obtain rfl := index_eq B u w hm i j hj
    exact ht

end PairedSigns
end Langlands.Endoscopy.Weighted.WeylCup.WordPair
