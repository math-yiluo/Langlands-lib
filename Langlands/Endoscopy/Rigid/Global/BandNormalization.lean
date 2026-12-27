import Langlands.Endoscopy.Rigid.Global.BandDelta
import Langlands.Endoscopy.Rigid.Global.InfiniteResidues
import Langlands.Endoscopy.Rigid.Global.InflationRestriction
import Langlands.Endoscopy.Rigid.Global.TorusFamily
import Langlands.Endoscopy.Rigid.TorusLevelEvaluation
import Langlands.Endoscopy.Rigid.YbarPlusTorNormProof

/-! # Normalization of the band arrow in global torus duality -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

universe u w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}

local notation "K" => AlgebraicClosure F

section Abelian

variable {G : Type w} [CommGroup G] [MulDistribMulAction Gal(AlgebraicClosure F/F) G]
  {Z : Subgroup G}

variable (ιF Z) in
/-- Pointwise group of locally constant equivariant band homomorphisms with image in `Z`. -/
def invariantSubgroup : Subgroup (P ιF K →* G) where
  carrier := {f | IsLocallyConstant f ∧ (∀ x, f x ∈ Z) ∧
    ∀ (σ : Gal(AlgebraicClosure F/F)) x, f (σ • x) = σ • f x}
  one_mem' := (1 : InvariantHom ιF Z).property
  mul_mem' := by
    rintro f g ⟨hf, hZ, hσ⟩ ⟨hg, hZ', hσ'⟩
    refine ⟨hf.mul hg, fun x => Z.mul_mem (hZ x) (hZ' x), fun σ x => ?_⟩
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, hσ, hσ', smul_mul']
  inv_mem' := by
    rintro f ⟨hf, hZ, hσ⟩
    refine ⟨hf.inv, fun x => Z.inv_mem (hZ x), fun σ x => ?_⟩
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, hσ, smul_inv']

instance InvariantHom.instCommGroup : CommGroup (InvariantHom ιF Z) :=
  inferInstanceAs (CommGroup (invariantSubgroup ιF Z))

/-- Restriction to the band with abelian coefficients. -/
def restrictionHom (E : PExtension ιF) : RigidH1 E G Z →* InvariantHom ιF Z where
  toFun := restriction E (by rw [Subgroup.center_eq_top]; exact le_top)
  map_one' := rfl
  map_mul' x y := Quotient.inductionOn₂ x y (fun _ _ => rfl)

end Abelian

variable (ιF) (X : TorusObject F)
local notation "C" => torusCoefficients (AlgebraicClosure F) X.q
local notation "Pts" => affinePoints X.S.toGrp (CommAlgCat.of F (AlgebraicClosure F))

/-- The quotient-lattice version of the degree-zero dual character divisors. -/
abbrev TorusResidues := ↥(allowedResidues ιF C)

/-- The geometric version of `Hom_F(P,Z)` inside the torus points. -/
abbrev TorusBandHom := InvariantHom ιF (pointSubgroup K X.z)

/-- The top right arrow of the first diagram in Theorem 3.7.3. -/
def torusResidues (hX : IsTorusPair X) : TorusPlusTor ιF X.q →ₗ[ℤ] TorusResidues ιF X := by
  have : Module.IsTorsionFree ℤ (Ylat F K X.Sbar) :=
    RationalCocharacterLift.torsionFree_cocharacterLattice K
      (IsTorus.baseChange («K» := K) hX.global.isTorus_bar)
  exact globalResidues ιF C

/-- The right vertical isomorphism, before imposing the evaluation formula. -/
abbrev TorusBandMap := TorusResidues ιF X ≃+ Additive (TorusBandHom ιF X)

variable {ιF X}

/-- Match a band homomorphism with a residue family at a common finite level. -/
def BandCorrespondsAt (i : Index F) (a : TorusResidues ιF X) (φ : TorusBandHom ιF X) : Prop :=
  a.val.support ⊆ i.places ∧ ∃ ψ : LevelPoints ιF i K →* Pts,
    φ.val = ψ.comp (proj ιF i K).toMonoidHom ∧ ∀ v : Place F,
      ∃ (y : Ylat F K X.Sbar) (lam : Ylat F K X.S), (C).inner.mkQ y = a.val v ∧
        latticeMap X.q lam = (i.level.order : ℕ) • y ∧
        ∀ (x : Kˣ) (hx : x ^ (i.level.order : ℕ) = 1),
          ψ (LevelPoints.delta ιF i v 1 x hx) = cocharacterEval lam x

theorem BandCorrespondsAt.mono {i j : Index F} {a : TorusResidues ιF X}
    {φ : TorusBandHom ιF X} (hc : BandCorrespondsAt i a φ) (h : i ≤ j) :
    BandCorrespondsAt j a φ := by
  obtain ⟨hs, ψ, he, hv⟩ := hc
  refine ⟨hs.trans h.2, ψ.comp (LevelPoints.transition ιF K h), ?_, fun v => ?_⟩
  · apply MonoidHom.ext
    intro x
    rw [he]
    exact congrArg ψ (proj_transition h x).symm
  obtain ⟨y, lam, hy, heq, hd⟩ := hv v
  let m := (j.level.order : ℕ) / (i.level.order : ℕ)
  have hm : m * (i.level.order : ℕ) = (j.level.order : ℕ) := Nat.div_mul_cancel h.1.2
  refine ⟨y, m • lam, hy, ?_, fun x hx => ?_⟩
  · rw [map_nsmul, heq, smul_smul, hm]
  · have hx' : (x ^ m) ^ (i.level.order : ℕ) = 1 := by rw [← pow_mul, hm, hx]
    rw [MonoidHom.comp_apply, LevelPoints.transition_delta h 1 hx' hx rfl, map_one,
      hd, cocharacterEval_nsmul, cocharacterEval_pow]

/-- The band isomorphism evaluated on the identity coordinates. -/
def IsTorusBandMap (B : TorusBandMap ιF X) : Prop :=
  ∀ a, ∃ i : Index F, BandCorrespondsAt i a (B a).toMul

theorem IsTorusBandMap.onTower {B : TorusBandMap ιF X} (h : IsTorusBandMap B)
    (T : Tower F) (a : TorusResidues ιF X) :
    ∃ n, ∀ m ≥ n, BandCorrespondsAt (T.stage m) a (B a).toMul := by
  obtain ⟨i, hi⟩ := h a
  obtain ⟨n, hn⟩ := T.covers i
  exact ⟨n, fun _ hm => hi.mono (Index.trans hn (T.mono hm))⟩

/-- Commutativity of the band square, including the normalization of the right arrow. -/
def TorusFamily.Band {E : PExtension ιF} (I : TorusFamily E) : Prop :=
  ∀ (X : TorusObject F) (hX : IsTorusPair X), ∃ B : TorusBandMap ιF X,
    IsTorusBandMap B ∧ ∀ x, restrictionHom E (I X hX x).toMul = (B (torusResidues ιF X hX x)).toMul

end Langlands.Endoscopy.Rigid.Global
