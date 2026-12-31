import Langlands.Endoscopy.Weighted.ReferencePinnedLifts
import Langlands.Endoscopy.TransferFactor.SimpleTitsComparisonProof

/-! # The absolute geometric word for a rational splitting -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Weighted.AbsoluteWord.TitsAction
open GroupScheme Group.RootBase TransferFactor LinearAlgebra.RootDatumEllipticDescent
open TransferFactor.Splitting
set_option maxHeartbeats 3600000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false

section Coefficients
variable {I X Y Γ : Type} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  [Finite I] [P.IsReduced] (b : P.Base) [Group Γ] (a : Γ →* P.Aut)

/-- Pairs of an absolute root action and a coefficient action with
matching based part. -/
def compatible : Subgroup (P.Aut × Γ) where
  carrier g := basedProj b g.1 = a g.2
  one_mem' := (map_one _).trans (map_one _).symm
  mul_mem' {g h} hg hh := by
    change basedProj b (g.1 * h.1) = a (g.2 * h.2)
    rw [map_mul,map_mul]
    exact congrArg₂ (· * ·) hg hh
  inv_mem' {g} hg := by
    change basedProj b g.1⁻¹ = a g.2⁻¹
    rw [map_inv,map_inv]
    exact congrArg Inv.inv hg

def rootMap : compatible b a →* P.Aut := (MonoidHom.fst _ _).comp (compatible b a).subtype

def coeffMap : compatible b a →* Γ := (MonoidHom.snd _ _).comp (compatible b a).subtype

def embedWeyl : P.weylGroup →* compatible b a where
  toFun w := ⟨(w.val,1),show basedProj b w.val = a 1 by rw [proj_weyl,map_one]⟩
  map_one' := rfl
  map_mul' x y := Subtype.ext (Prod.ext rfl (one_mul _).symm)

variable {Λ : Type} [Group Λ] (r : Λ →* P.Aut) (c : Λ →* Γ)
  (h : ∀ g, basedProj b (r g) = a (c g))

def pair : Λ →* compatible b a := (r.prod c).codRestrict _ h

end Coefficients

section Signs
variable {K : Type} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)
private local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
private local instance : p.rootDatum.IsReduced := p.isReduced
variable {L H : Type} [Group L] [Group H] [MulDistribMulAction L H]
  (f : L →* p.rootDatum.Aut) (e : rationalPoints G →* H)
  (hr : ∀ (g : L) (i : p.base.support), g • e (p.titsNormalizerPoint i).val =
      e (p.titsNormalizerPoint (starSimple p.base (f g) i)).val)

private def sign (a : p.rootIndex) : H := e (rationalPoints.map p.inclusion (corootValue p a (-1)))

private theorem sign_opp (i : p.rootIndex) : sign p e (p.rootDatum.reflectionPerm i i) = sign p e i := by
  rw [sign,sign,corootValue_neg,← map_inv,inv_neg_one]

private theorem sign_simple (j : p.base.support) (i : p.rootIndex) :
    sign p e (p.rootDatum.reflectionPerm j i) =
      e (p.titsNormalizerPoint j).val * sign p e i * (e (p.titsNormalizerPoint j).val)⁻¹ := by
  symm
  apply mul_inv_eq_iff_eq_mul.mpr
  rw [sign,sign,← map_mul,← map_mul,simple_label]

include hr in
/-- Transport on the simple lifts forces transport on all coroot signs. -/
theorem signs (g : L) (i : p.rootIndex) :
    g • e (rationalPoints.map p.inclusion (corootValue p i (-1))) =
      e (rationalPoints.map p.inclusion (corootValue p ((basedProj p.base (f g)).indexEquiv i) (-1))) := by
  let σ := basedProj p.base (f g)
  refine RootPairing.Base.induction_reflect (b := p.base)
    (p := fun a => g • sign p e a = sign p e (σ.indexEquiv a)) i ?_ ?_ ?_
  · intro a ha
    rw [sign_opp,indexEquiv_reflectionPerm,sign_opp,ha]
  · intro a ha
    let j : p.base.support := ⟨a,ha⟩
    change g • e (rationalPoints.map p.inclusion (corootValue p j (-1))) =
      e (rationalPoints.map p.inclusion (corootValue p (starSimple p.base (f g) j) (-1)))
    rw [← simple_square,← simple_square,map_mul,map_mul,smul_mul',hr]
  · intro a j ha hj
    rw [sign_simple p e ⟨j,hj⟩,indexEquiv_reflectionPerm,smul_mul',smul_mul',smul_inv',hr,ha]
    exact (sign_simple p e (starSimple p.base (f g) ⟨j,hj⟩) (σ.indexEquiv a)).symm
end Signs

section Galois
variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (d : GaloisPinningData F K G)
private local instance : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance
private local instance : d.toSplitPinning.rootDatum.IsReduced := d.toSplitPinning.isReduced
local notation "B" => d.toSplitPinning.base
local notation "A" => G.affinePoints (CommAlgCat.of F K)

/-- The Weyl subgroup has trivial coefficient action. -/
@[instance_reducible] def coefficients : MulDistribMulAction (compatible B d.galoisAction) A :=
  MulDistribMulAction.compHom _ (coeffMap B d.galoisAction)

attribute [local instance] coefficients

def ofSplitting (hd : IsRationalSplitting d) :
    Lifts (G := A) (U := rationalPoints d.toSplitPinning.torus.toGrp) B (rootMap B d.galoisAction) := by
  let f := rootMap B d.galoisAction
  let e := (basePoints F K G).toMonoidHom
  have hr : ∀ (g : compatible B d.galoisAction) (i : (B).support),
      g • e (d.toSplitPinning.titsNormalizerPoint i).val =
        e (d.toSplitPinning.titsNormalizerPoint (starSimple B (f g) i)).val := by
    intro g i
    refine SimpleTitsComparison.smul_titsNormalizerPoint d hd g.val.2 i _ ?_
    have hg : basedProj B (f g) = d.galoisAction g.val.2 := g.property
    rw [← hg]
    rfl
  exact geometric d.toSplitPinning f (embedWeyl B d.galoisAction) (fun _ => rfl) e hr
    (signs d.toSplitPinning f e hr)

variable {Λ : Type} [Group Λ] (hd : IsRationalSplitting d)
  (r : Λ →* d.toSplitPinning.rootDatum.Aut) (c : Λ →* Gal(K/F))
  (h : ∀ g, r g * (d.galoisAction (c g))⁻¹ ∈ d.toSplitPinning.rootDatum.weylGroup)

include hd in
theorem based_iff (g : Λ) : basedProj B (r g) = d.galoisAction (c g) ↔
    r g * (d.galoisAction (c g))⁻¹ ∈ d.toSplitPinning.rootDatum.weylGroup := by
  constructor
  · intro he
    rw [← he]
    exact (part B (r g)).property
  · intro hw
    apply eq_of_mem_based B (basedProj_mem B _) (hd.1 (c g))
    have hu := d.toSplitPinning.rootDatum.weylGroup.mul_mem (basedProj_mul_inv_mem B (r g)) hw
    rwa [mul_assoc,inv_mul_cancel_left] at hu

include h hd in
theorem based_eq (g : Λ) : basedProj B (r g) = d.galoisAction (c g) :=
  (based_iff d hd r c g).mpr (h g)

/-- The normalizer component for a root action over a given Galois action. -/
def normalizer (l : Λ) : A :=
  basePoints F K G ((canonicalTitsProduct K _ d.toSplitPinning).choose (part B (r l))).val

/-- The action on geometric points is the one induced by the coefficient homomorphism. -/
def absolute : let := MulDistribMulAction.compHom A c
    AbsoluteWord d.rootIndex (normalizer d r) := by
  let := MulDistribMulAction.compHom A c
  exact (ofSplitting d hd).word (pair B d.galoisAction r c (based_eq d hd r c h))
    (MonoidHom.id A) (fun _ _ => rfl)

theorem absolute_law : let := MulDistribMulAction.compHom A c
    (absolute d hd r c h).Law (fun i => corootValue d.toSplitPinning i (-1)) := by
  let := MulDistribMulAction.compHom A c
  exact (ofSplitting d hd).law

def absolute_tits : let := MulDistribMulAction.compHom A c
    (absolute d hd r c h).TitsData := by
  let := MulDistribMulAction.compHom A c
  exact (ofSplitting d hd).titsData (pair B d.galoisAction r c (based_eq d hd r c h))
    (MonoidHom.id A) (fun _ _ => rfl)
end Galois
end Langlands.Endoscopy.Weighted.AbsoluteWord.TitsAction
