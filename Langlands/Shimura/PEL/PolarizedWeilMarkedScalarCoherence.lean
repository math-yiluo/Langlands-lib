import Langlands.Shimura.PEL.PolarizedWeilMarkedReduction
import Langlands.Shimura.PEL.PolarizedWeilConstantHodgeGraphs
import Langlands.AbelianScheme.ConnectedEtaleRationalHomDescentProof

/-! # Coherence of rational marks under scalar change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AbelianScheme.ConnectedEtaleRationalHomDescent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option maxHeartbeats 2700000

namespace Langlands.Shimura.PEL.PolarizedWeilLevel

local notation "pr[" f "," obj "]" => pullback.fst (obj).X.hom f

private theorem abelianHom_ext_of_hom {S : Scheme} {X Y : AbelianScheme S}
    {f g : X ⟶ Y} (h : hom f = hom g) : f = g := by
  apply Additive.toMul.injective
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  exact h

private theorem pullbackHom_ext_fst {S T : Scheme} (b : T ⟶ S) {Z : AbelianScheme T} {X : AbelianScheme S}
    {f g : Z ⟶ (baseChange b).obj X} (h : hom f ≫ pr[b, X] = hom g ≫ pr[b, X]) : f = g := by
  apply abelianHom_ext_of_hom
  apply pullback.hom_ext
  · exact h
  · exact (groupHom f).hom.hom.w.trans (groupHom g).hom.hom.w.symm

private theorem pullbackHom_ext_fst_fst {S T Q : Scheme} (b : T ⟶ S) (c : Q ⟶ T)
    {Z : AbelianScheme Q} {X : AbelianScheme S} {f g : Z ⟶ (baseChange c).obj ((baseChange b).obj X)}
    (h : hom f ≫ pr[c, (baseChange b).obj X] ≫ pr[b, X] =
      hom g ≫ pr[c, (baseChange b).obj X] ≫ pr[b, X]) : f = g := by
  apply pullbackHom_ext_fst c
  apply pullback.hom_ext
  · simpa only [Category.assoc] using h
  · let V := (baseChange b).obj X
    let W := (baseChange c).obj V
    have hp : pr[c, V] ≫ V.X.hom = W.X.hom ≫ c := pullback.condition
    have hf : hom f ≫ W.X.hom = Z.X.hom := (groupHom f).hom.hom.w
    have hg : hom g ≫ W.X.hom = Z.X.hom := (groupHom g).hom.hom.w
    change (hom f ≫ pr[c, V]) ≫ V.X.hom = (hom g ≫ pr[c, V]) ≫ V.X.hom
    calc
      _ = (hom f ≫ W.X.hom) ≫ c :=
        (Category.assoc _ _ _).trans ((congrArg (hom f ≫ ·) hp).trans (Category.assoc _ _ _).symm)
      _ = (hom g ≫ W.X.hom) ≫ c := congrArg (· ≫ c) (hf.trans hg.symm)
      _ = _ :=
        ((Category.assoc _ _ _).trans ((congrArg (hom g ≫ ·) hp).trans (Category.assoc _ _ _).symm)).symm

@[reassoc] private theorem pullback_map_projection {S T : Scheme} (b : T ⟶ S)
    {X Y : AbelianScheme S} (a : X ⟶ Y) :
    hom ((baseChange b).map a) ≫ pr[b, Y] = pr[b, X] ≫ hom a :=
  ConnectedEtaleRationalHomDescent.hom_baseChange_map_fst b a

@[reassoc] theorem constantReductionIso_projection {S T Q : Scheme} (s : S ⟶ T) (q : Q ⟶ S)
    {r : Q ⟶ T} (h : q ≫ s = r) (B : AbelianScheme T) :
    hom (constantReductionIso s q h B).hom ≫ pr[r, B] = pr[q, (baseChange s).obj B] ≫ pr[s, B] := by
  subst r
  simpa only [constantReductionIso, NatIso.trans_app, eqToIso_refl, Iso.refl_trans,
    baseChangeCompNatIso, NatIso.ofComponents.app, Iso.symm_hom] using hom_baseChangeCompIso_inv_fst s q B

@[reassoc] private theorem changeReductionIso_projection {S T Q : Scheme} (b : T ⟶ S)
    (i : Q ≅ T) {q : Q ⟶ S} (h : i.hom ≫ b = q) (X : AbelianScheme S) :
    hom (changeReductionIso b i h X).hom ≫ pr[i.hom, (baseChange b).obj X] ≫ pr[b, X] = pr[q, X] := by
  subst q
  simpa only [changeReductionIso, NatIso.trans_app, eqToIso_refl, Iso.refl_trans,
    baseChangeCompNatIso, NatIso.ofComponents.app] using hom_baseChangeCompIso_hom_fst b i.hom X

variable {S S' T Q Q' : Scheme} (a : S' ⟶ S) (b : T ⟶ S) (b' : T ⟶ S') (hb : b' ≫ a = b)
  (i : Q ≅ T) (i' : Q' ≅ T) {q : Q ⟶ S} {q' : Q' ⟶ S'} (hq : i.hom ≫ b = q) (hq' : i'.hom ≫ b' = q')
  (v : Q' ⟶ Q) (hv : v ≫ i.hom = i'.hom) (hsq : q' ≫ a = v ≫ q)

local notation "sq[" X "]" => baseChangeSquareIso a q q' v hsq X
local notation "cb[" X "]" => constantReductionIso a b' hb X
local notation "ir[" X "]" => constantReductionIso i.hom v hv X

/-- The reduction comparison for a scalar-extended source scheme is
compatible with direct and successive base change. -/
theorem changeReductionIso_square (X : AbelianScheme S) :
    changeReductionIso b' i' hq' ((baseChange a).obj X) ≪≫ (baseChange i'.hom).mapIso (cb[X]) =
      sq[X] ≪≫ (baseChange v).mapIso (changeReductionIso b i hq X) ≪≫ ir[(baseChange b).obj X] := by
  apply Iso.ext
  apply pullbackHom_ext_fst_fst b i'.hom
  simp only [Iso.trans_hom, Functor.mapIso_hom, hom_comp, Category.assoc,
    pullback_map_projection_assoc, constantReductionIso_projection_assoc, changeReductionIso_projection_assoc,
    constantReductionIso_projection, changeReductionIso_projection]
  exact (hom_baseChangeSquareIso_fst a q q' v hsq X).symm

variable {s : S ⟶ T} {s' : S' ⟶ T} (hs : a ≫ s = s') (hi : q ≫ s = i.hom) (hi' : q' ≫ s' = i'.hom)

/-- The direct reference and its scalar extension have compatible
canonically reduced reference isomorphisms. -/
theorem constantReductionIso_square (B : AbelianScheme T) :
    (baseChange q').mapIso (constantReductionIso s a hs B) ≪≫ constantReductionIso s' q' hi' B =
      sq[(baseChange s).obj B] ≪≫
        (baseChange v).mapIso (constantReductionIso s q hi B) ≪≫ ir[B] := by
  apply Iso.ext
  apply pullbackHom_ext_fst i'.hom
  simp only [Iso.trans_hom, Functor.mapIso_hom, hom_comp, Category.assoc, pullback_map_projection_assoc,
    constantReductionIso_projection_assoc, constantReductionIso_projection]
  simpa only [Category.assoc] using
    (congrArg (· ≫ pr[s, B]) (hom_baseChangeSquareIso_fst a q q' v hsq ((baseChange s).obj B))).symm

variable [QuasiSeparatedSpace S] [QuasiSeparatedSpace S'] [QuasiSeparatedSpace T]
  [QuasiSeparatedSpace Q] [QuasiSeparatedSpace Q']

local notation "rat" => rationalization Q'
local notation "F" => rationalBaseChange v
local notation "G" => rationalBaseChange i.hom
local notation "G'" => rationalBaseChange i'.hom

private theorem rationalize_mapIso_baseChange {S T : Scheme} (b : T ⟶ S) {X Y : AbelianScheme S}
    (e : X ≅ Y) :
    (rationalization T).mapIso ((baseChange b).mapIso e) =
      (rationalBaseChange b).mapIso ((rationalization S).mapIso e) := by
  apply Iso.ext
  exact (rationalBaseChangeHom_ofHom b e.hom).symm

include hv in
/-- The quotient reference mark of the canonically marked scalar extension
is the scalar extension of the old quotient reference mark, followed by
the comparison with the direct constant reference. -/
theorem quotientReferenceMark_scalar (X : AbelianScheme S) (B : AbelianScheme T)
    (e : Rationalization.of ((baseChange b).obj X) ≅ Rationalization.of B) :
    let X' := (baseChange a).obj X
    let cₛ := (rat).mapIso ((baseChange q').mapIso (constantReductionIso s a hs B))
    let e' := (rationalization T).mapIso (cb[X]) ≪≫ e
    let m := rationalMarkChangeReduction b i hq e ≪≫ ((rationalization Q).mapIso
      (constantReductionIso s q hi B)).symm
    rationalMarkChangeReduction b' i' hq' (X := X') e' ≪≫
        ((rat).mapIso (constantReductionIso s' q' hi' B)).symm =
      (rat).mapIso (sq[X]) ≪≫ (F).mapIso m ≪≫
        ((rat).mapIso (sq[(baseChange s).obj B])).symm ≪≫ cₛ := by
  dsimp only
  let rX := (rat).mapIso (sq[X])
  let rB := (rat).mapIso (sq[(baseChange s).obj B])
  let J := (rationalization Q).mapIso (constantReductionIso s q hi B)
  let J' := (rat).mapIso (constantReductionIso s' q' hi' B)
  let jX := (rationalization Q).mapIso (changeReductionIso b i hq X)
  let jX' := (rat).mapIso (changeReductionIso b' i' hq' ((baseChange a).obj X))
  let cₛ := (rat).mapIso ((baseChange q').mapIso (constantReductionIso s a hs B))
  let cₓ := (rationalization T).mapIso (cb[X])
  let u := (rat).mapIso (ir[(baseChange b).obj X])
  let w := (rat).mapIso (ir[B])
  have hx : jX' ≪≫ (G').mapIso cₓ = rX ≪≫ (F).mapIso jX ≪≫ u := by
    simpa only [Functor.mapIso_trans, rationalize_mapIso_baseChange, jX, jX', cₓ, rX, u] using
      congrArg (fun c => (rat).mapIso c) (changeReductionIso_square a b b' hb i i' hq hq' v hv hsq X)
  have hB : cₛ ≪≫ J' = rB ≪≫ (F).mapIso J ≪≫ w := by
    simpa only [Functor.mapIso_trans, rationalize_mapIso_baseChange, cₛ, J', rB, J, w] using
      congrArg (fun c => (rat).mapIso c) (constantReductionIso_square a i i' v hv hsq hs hi hi' B)
  have hu : u ≪≫ (G').mapIso e = (F).mapIso ((G).mapIso e) ≪≫ w := by
    apply Iso.ext
    exact (constantReductionIso_comp i.hom v hv e.hom).symm
  have hw : w ≪≫ J'.symm = ((F).mapIso J).symm ≪≫ rB.symm ≪≫ cₛ := by
    have he := congrArg (fun c => ((rB ≪≫ (F).mapIso J).symm ≪≫ c) ≪≫ J'.symm) hB
    simpa only [Iso.trans_symm, Iso.trans_assoc, Iso.self_symm_id, Iso.symm_self_id_assoc,
      Iso.trans_refl, Iso.refl_trans] using he.symm
  change (jX' ≪≫ (G').mapIso (cₓ ≪≫ e)) ≪≫ J'.symm =
    rX ≪≫ (F).mapIso ((jX ≪≫ (G).mapIso e) ≪≫ J.symm) ≪≫ rB.symm ≪≫ cₛ
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_assoc]
  rw [← Iso.trans_assoc jX', hx]
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc u, hu]
  simp only [Iso.trans_assoc, hw]

/-- Successive base change, followed by the comparison along an equality of
composites, is the constant reduction comparison. -/
theorem baseChangeCompIso_symm_trans_eqToIso {S₁ S₂ S₃ : Scheme} (b₁ : S₂ ⟶ S₁) (c₁ : S₃ ⟶ S₂)
    {d₁ : S₃ ⟶ S₁} (h : c₁ ≫ b₁ = d₁) (X : AbelianScheme S₁) :
    (baseChangeCompIso b₁ c₁ X).symm ≪≫ eqToIso (congrArg (fun t => (baseChange t).obj X) h) =
      constantReductionIso b₁ c₁ h X := by
  subst h
  simp only [constantReductionIso, NatIso.trans_app, eqToIso_refl, Iso.refl_trans, Iso.trans_refl,
    baseChangeCompNatIso, NatIso.ofComponents.app]

section ReferenceMark

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

/-- The reference marking attached to a residue marking is its transport to
the quotient presentation followed by the inverse rationalized reference
isomorphism. -/
theorem polarizedReferenceMarkEquiv_apply (P₀ : Prerequisites.{0})
    {D₀ : Type} [Ring D₀] [Algebra ℚ D₀] [StarRing D₀]
    {S₀ T₀ Q₀ : Scheme.{0}} [QuasiSeparatedSpace T₀] [QuasiSeparatedSpace S₀] [QuasiSeparatedSpace Q₀]
    (b₀ : T₀ ⟶ S₀) (i₀ : Q₀ ≅ T₀) {q₀ : Q₀ ⟶ S₀} (hq₀ : i₀.hom ≫ b₀ = q₀)
    (Y₀ : PolarizedAction P₀.preservation P₀.composition P₀.unitCoherence
      P₀.associativity P₀.comparison P₀.symmetry P₀.stability P₀.square P₀.universality T₀ D₀)
    {B₀ : AbelianScheme S₀}
    (j₀ : (baseChange q₀).obj B₀ ≅ (baseChange i₀.hom).obj Y₀.actionObj.abelianScheme)
    (X₀ : PolarizedAction P₀.preservation P₀.composition P₀.unitCoherence
      P₀.associativity P₀.comparison P₀.symmetry P₀.stability P₀.square P₀.universality S₀ D₀)
    (e : Rationalization.of ((baseChange b₀).obj X₀.actionObj.abelianScheme) ≅
      Rationalization.of Y₀.actionObj.abelianScheme) :
    polarizedReferenceMarkEquiv P₀ b₀ i₀ hq₀ Y₀ j₀ X₀ e =
      rationalMarkChangeReduction b₀ i₀ hq₀ e ≪≫ ((rationalization Q₀).mapIso j₀).symm :=
  rfl

end ReferenceMark

section MarkedStep

open Langlands.AlgebraicGeometry.AffineCechDeRham

/-- If a reduced marking factors as the reduction of a rational isomorphism
of the lifts followed by a second marking, the two markings transport the
same Hodge step. -/
theorem markedHodgeF1_eq_of_trans {R₁ : Type} [CommRing R₁] [IsLocalRing R₁] [IsArtinianRing R₁]
    [Algebra ℚ R₁] {I₁ : Ideal R₁} [IsLocalRing (R₁ ⧸ I₁)]
    {A₁ B₁ C₁ : AbelianScheme (Spec (CommRingCat.of R₁))}
    {g : Rationalization.of A₁ ≅ Rationalization.of B₁}
    {f : Rationalization.of (Langlands.AbelianScheme.quotientBaseChange I₁ B₁) ≅
      Rationalization.of (Langlands.AbelianScheme.quotientBaseChange I₁ C₁)}
    {e : Rationalization.of (Langlands.AbelianScheme.quotientBaseChange I₁ A₁) ≅
      Rationalization.of (Langlands.AbelianScheme.quotientBaseChange I₁ C₁)}
    (hgf : rationalBaseChangeIso (quotientBaseMap I₁) g ≪≫ f = e) (hI : I₁ * I₁ = ⊥)
    (U₁ : Scheme.AffineOpenCover.{0} A₁.X.left) (V₁ : Scheme.AffineOpenCover.{0} B₁.X.left)
    (W₁ : Scheme.AffineOpenCover.{0} C₁.X.left) [Finite U₁.I₀] [Finite V₁.I₀] [Finite W₁.I₀] :
    markedHodgeF1 hI V₁ W₁ f = markedHodgeF1 hI U₁ W₁ e :=
  ((markedHodgeF1_eq_iff hI U₁ V₁ W₁ e f).mpr
    ⟨g, by rw [← hgf, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]⟩).symm

end MarkedStep

section Coefficients

open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.AlgebraicGeometry.FirstOrderLifts

variable {κ : Type} [Field κ] [Algebra ℚ κ] {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ))

local notation "R[" n "]" => TrivSqZeroExt κ (Fin n → κ)
local notation "J[" n "]" => TrivSqZeroExt.kerIdeal κ (Fin n → κ)
local notation "pₒ" n => Spec.map (fstMap κ n)
local notation "cₒ" n => Spec.map (constMap κ n)
local notation "tₒ" => Spec.map (tangentMap κ φ)
local notation "ρₒ" n => coefficientResidueSchemeIso κ n

/-- The closed points of the two split first-order test spectra are compatible
with the spectrum of a coefficient map. -/
theorem fstMap_comp_tangentMap_spec : (pₒ l) ≫ tₒ = pₒ k := by
  rw [← Spec.map_comp, tangentMap_fstMap]

/-- The structure maps of the two split first-order test spectra are
compatible with the spectrum of a coefficient map. -/
theorem tangentMap_comp_constMap_spec : tₒ ≫ (cₒ k) = cₒ l := by
  rw [← Spec.map_comp, constMap_tangentMap]

/-- The coefficient map induces the identity on the residue presentations. -/
theorem coefficientQuotientMap_comp_residue :
    letI := coefficientAlgebra φ
    scalarQuotientBaseMap (coefficientAlgebra_preservesIdeal φ) ≫ (ρₒ k).hom = (ρₒ l).hom := by
  letI := coefficientAlgebra φ
  have h1 := congrArg (scalarQuotientBaseMap (coefficientAlgebra_preservesIdeal φ) ≫ ·)
    (coefficientQuotient_comp_constant κ k)
  have h2 := congrArg (· ≫ (cₒ k)) (scalarQuotient_comm (coefficientAlgebra_preservesIdeal φ))
  have h3 := congrArg (quotientBaseMap J[l] ≫ ·) (tangentMap_comp_constMap_spec φ)
  have h4 := coefficientQuotient_comp_constant κ l
  exact h1.symm.trans ((Category.assoc _ _ _).symm.trans (h2.symm.trans
    ((Category.assoc _ _ _).trans (h3.trans h4))))

/-- The scalar composition comparison of a constant abelian scheme is the
constant reduction comparison along the coefficient map. -/
theorem scalarBaseChangeCompIso_eq_constantReductionIso (X : AbelianScheme (Spec (.of κ))) :
    letI := coefficientAlgebra φ
    letI := coefficientAlgebra_tower φ
    scalarBaseChangeCompIso (R := R[k]) (T := R[l]) X =
      constantReductionIso (cₒ k) tₒ (tangentMap_comp_constMap_spec φ) X := by
  letI := coefficientAlgebra φ
  letI := coefficientAlgebra_tower φ
  have e := baseChangeCompIso_symm_trans_eqToIso (cₒ k) tₒ (tangentMap_comp_constMap_spec φ) X
  exact e

/-- The quotient reference mark of a scalar-extended marking along a
coefficient map is the direct scalar extension of the original quotient
reference mark. -/
theorem quotientReferenceMark_coefficient (X : AbelianScheme (Spec (.of R[k])))
    (B : AbelianScheme (Spec (.of κ)))
    (e : Rationalization.of ((baseChange (pₒ k)).obj X) ≅ Rationalization.of B) :
    letI := coefficientAlgebra φ
    letI := coefficientAlgebra_tower φ
    letI := coefficientAlgebra_tower_rat φ
    rationalMarkChangeReduction (pₒ l) (ρₒ l) (coefficientResidueSchemeIso_comp κ l)
        (X := (baseChange tₒ).obj X)
        ((rationalization (Spec (.of κ))).mapIso
          (constantReductionIso tₒ (pₒ l) (fstMap_comp_tangentMap_spec φ) X) ≪≫ e) ≪≫
      ((rationalization _).mapIso (constantReductionIso (cₒ l) (quotientBaseMap J[l])
        (coefficientQuotient_comp_constant κ l) B)).symm =
    scalarDirectMark (R := R[k]) (T := R[l]) (coefficientAlgebra_preservesIdeal φ) B
      (rationalMarkChangeReduction (pₒ k) (ρₒ k) (coefficientResidueSchemeIso_comp κ k) e ≪≫
        ((rationalization _).mapIso (constantReductionIso (cₒ k) (quotientBaseMap J[k])
          (coefficientQuotient_comp_constant κ k) B)).symm) := by
  letI := coefficientAlgebra φ
  letI := coefficientAlgebra_tower φ
  letI := coefficientAlgebra_tower_rat φ
  refine (quotientReferenceMark_scalar tₒ (pₒ k) (pₒ l) (fstMap_comp_tangentMap_spec φ) (ρₒ k) (ρₒ l)
    (coefficientResidueSchemeIso_comp κ k) (coefficientResidueSchemeIso_comp κ l)
    (scalarQuotientBaseMap (coefficientAlgebra_preservesIdeal φ))
    (coefficientQuotientMap_comp_residue φ) (scalarQuotient_comm (coefficientAlgebra_preservesIdeal φ))
    (tangentMap_comp_constMap_spec φ) (coefficientQuotient_comp_constant κ k)
    (coefficientQuotient_comp_constant κ l) X B e).trans ?_
  unfold scalarDirectMark scalarQuotientIso0 scalarCompReductionIso
  rw [scalarBaseChangeCompIso_eq_constantReductionIso φ B]
  simp only [Iso.trans_assoc]
  rfl

end Coefficients

end Langlands.Shimura.PEL.PolarizedWeilLevel
