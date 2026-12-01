import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianPoincareTensorStatement
import Langlands.AbelianScheme.PolarizedFiniteLevel.PoincareReducedMarking
import Langlands.AbelianScheme.PolarizedFiniteLevel.QuasiSeparatedDualWitness
import Langlands.AbelianScheme.PoincareTensorUniqueness
import Langlands.AbelianScheme.CrossCupReducedSwap

/-! # The Poincaré tensors of the actual duals over an Artinian base -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard

/-- Induction on rational homomorphisms of abelian schemes, with the addition of
rational homomorphisms. -/
theorem hom0_inductionOn {S : Scheme.{u}} {X Y : AbelianScheme S} {motive : Hom0 X Y → Prop}
    (a : Hom0 X Y) (tmul : ∀ (q : ℚ) (f : X ⟶ Y), motive (q ⊗ₜ[ℤ] f))
    (add : ∀ a b : Hom0 X Y, motive a → motive b → motive (a + b)) : motive a :=
  TensorProduct.inductionOn a tmul add

/-- A finite affine open cover of a quasi-compact scheme. -/
def finiteAffineCover (X : Scheme.{u}) [CompactSpace X] : FiniteDeRhamAffineCover X :=
  let h := exists_trivializingRefinement X.affineOpenCover (fun k : Empty => k.elim)
  ⟨h.choose, h.choose_spec.choose_spec.1⟩

variable (P : Prerequisites.{u}) {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
  [Algebra ℚ R]

/-- Every abelian scheme over the Artinian base with the Library's dual witness
and a finite affine cover of its dual. -/
def artinianPoincareDual : ArtinianPoincareDualFamily (R := R) P := fun A =>
  ⟨DualWitness.ofQuasiSeparated A,
    @finiteAffineCover _ (QuasiCompact.compactSpace_of_compactSpace
      ((DualWitness.ofQuasiSeparated A).dual P).X.hom)⟩

variable {P} (dual : ArtinianPoincareDualFamily (R := R) P)

/-- For a family of chosen duals, the tensor of first de Rham classes whose cross
cup product refines to the first Chern class of the Poincaré bundle. -/
def poincareTensorOf : ArtinianPoincareTensorFamily P dual :=
  fun A U _ =>
    Classical.choose (exists_poincareTensor P.preservation A (dual A).witness.hasDual
      (dual A).witness.geometry (dual A).witness.inverseBundle (dual A).witness.evaluation
      P.stability P.composition P.unitCoherence P.associativity P.comparison P.symmetry U
      (dual A).cover)

set_option maxHeartbeats 1000000 in
/-- The defining property of the Poincaré tensor. -/
theorem poincareTensorOf_spec (A : AbelianScheme (Spec (CommRingCat.of R)))
    (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀] :
    RefinesToFirstChern (A.X ⊗ (dual A).abelian.X).hom
      (productAffineCover (abelianProductIsPullback A (dual A).abelian) U (dual A).cover)
      ((dual A).witness.poincare P)
      (crossCupH1 (πP := (A.X ⊗ (dual A).abelian.X).hom) rfl
        (abelianProductIsPullback A (dual A).abelian) U (dual A).cover
        (poincareTensorOf dual A U)) :=
  Classical.choose_spec (exists_poincareTensor P.preservation A (dual A).witness.hasDual
    (dual A).witness.geometry (dual A).witness.inverseBundle (dual A).witness.evaluation
    P.stability P.composition P.unitCoherence P.associativity P.comparison P.symmetry U
    (dual A).cover)

variable (I : Ideal R) [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥)

omit [IsLocalRing (R ⧸ I)] in
set_option maxHeartbeats 2000000 in
/-- The Poincaré tensors are preserved by simultaneous transport under a reduced
marking and its dual marking. -/
theorem poincareTensorOf_markingCompatible : (poincareTensorOf dual).MarkingCompatible I hI := by
  intro A A' U U' _ _ W e
  obtain ⟨iso⟩ := nonempty_marking_poincare_iso P I (dual A).witness (dual A').witness W
    ((dual A').witness.pullback P (quotientBaseMap I)) e.hom
    ((dual A).quotientDualMarking (dual A') I W e).hom
    ((dual A).quotientDualMarking_comp (dual A') I W e)
  exact tensorMap_deRhamPullbackH1_eq_of_firstChern hI e.hom
    ((dual A).quotientDualMarking (dual A') I W e).hom U (dual A).cover U' (dual A').cover
    (productReductionMap e.hom ((dual A).quotientDualMarking (dual A') I W e).hom)
    (productReductionMap_snd _ _) ((dual A).witness.poincare P) ((dual A').witness.poincare P)
    (productReductionMap_fstReduction _ _) (productReductionMap_sndReduction _ _)
    ((LineBundle.forget _).mapIso iso) (poincareTensorOf dual A U) (poincareTensorOf dual A' U')
    (poincareTensorOf_spec dual A U) (poincareTensorOf_spec dual A' U')

omit [IsLocalRing (R ⧸ I)] in
set_option maxHeartbeats 4000000 in
/-- Pullback of the Poincaré tensor by an endomorphism of the reduction on the
first factor equals pullback by the transported dual endomorphism on the second. -/
theorem poincareTensorOf_dualEndomorphism_integral (A : AbelianScheme (Spec (CommRingCat.of R)))
    (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
    (W : DualWitness (quotientBaseChange I A))
    (f : quotientBaseChange I A ⟶ quotientBaseChange I A) :
    TensorProduct.map (deRhamPullbackH1 hI U U f) LinearMap.id (poincareTensorOf dual A U) =
      TensorProduct.map LinearMap.id (deRhamPullbackH1 hI (dual A).cover (dual A).cover
        (((dual A).quotientIso I W).hom ≫ W.map P W f ≫ ((dual A).quotientIso I W).inv))
        (poincareTensorOf dual A U) := by
  let b := ((dual A).quotientIso I W).hom ≫ W.map P W f ≫ ((dual A).quotientIso I W).inv
  have hb : b ≫ ((dual A).witness.baseChangeIso P (quotientBaseMap I) W).hom =
      ((dual A).witness.baseChangeIso P (quotientBaseMap I) W).hom ≫ W.map P W f := by
    simp only [b, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨iso⟩ := nonempty_dualEndomorphism_poincare_iso P I (dual A).witness W f b hb
  have h := tensorMap_deRhamPullbackH1_eq_of_pullbackIso hI U (dual A).cover U (dual A).cover
    f (𝟙 _) (𝟙 _) b (productReductionMap f (𝟙 _)) (productReductionMap (𝟙 _) b)
    (productReductionMap_snd _ _) (productReductionMap_snd _ _)
    (productReductionMap_fstReduction _ _) (productReductionMap_sndReduction _ _)
    (productReductionMap_fstReduction _ _) (productReductionMap_sndReduction _ _)
    ((dual A).witness.poincare P) ((LineBundle.forget _).mapIso iso)
    (poincareTensorOf dual A U) (poincareTensorOf_spec dual A U)
  rwa [deRhamPullbackH1_id, deRhamPullbackH1_id] at h

set_option maxHeartbeats 1000000 in
/-- The rational dual endomorphism map on a rational multiple of an integral
endomorphism. -/
lemma dualEndomorphismHom0_tmul {S : Scheme.{u}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
    (W : DualWitness A) (q : ℚ) (f : A ⟶ A) :
    W.dualEndomorphismHom0 P (q ⊗ₜ[ℤ] f) = q ⊗ₜ[ℤ] (W.map P W f) :=
  dualHom0_tmul P.preservation P.composition P.unitCoherence P.associativity P.comparison
    P.symmetry P.stability W.hasDual W.hasDual _ W.inverseBundle W.evaluation W.inverseBundle
    W.evaluation W.geometry W.geometry q f

omit [IsLocalRing (R ⧸ I)] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] in
/-- The transported dual of a rational multiple of an integral endomorphism. -/
lemma quotientDualEndomorphism_tmul (A : AbelianScheme (Spec (CommRingCat.of R)))
    (W : DualWitness (quotientBaseChange I A)) (q : ℚ)
    (f : quotientBaseChange I A ⟶ quotientBaseChange I A) :
    (dual A).quotientDualEndomorphism I W (q ⊗ₜ[ℤ] f) =
      q ⊗ₜ[ℤ] (((dual A).quotientIso I W).hom ≫ W.map P W f ≫ ((dual A).quotientIso I W).inv) := by
  rw [ArtinianDeRhamDual.quotientDualEndomorphism, dualEndomorphismHom0_tmul]
  simp only [homToHom0_apply, comp0_tmul, one_mul, mul_one]

omit [IsLocalRing (R ⧸ I)] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] in
/-- The transported dual endomorphism map as a rational-linear map. -/
def quotientDualEndomorphismLinear (A : AbelianScheme (Spec (CommRingCat.of R)))
    (W : DualWitness (quotientBaseChange I A)) :
    Hom0 (quotientBaseChange I A) (quotientBaseChange I A) →ₗ[ℚ]
      Hom0 (quotientBaseChange I (dual A).abelian) (quotientBaseChange I (dual A).abelian) :=
  (comp0 _ _ _ (homToHom0 ((dual A).quotientIso I W).hom)).comp
    (((comp0 _ _ _).flip (homToHom0 ((dual A).quotientIso I W).inv)).comp
      (W.dualEndomorphismHom0 P))

omit [IsLocalRing (R ⧸ I)] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] in
lemma quotientDualEndomorphism_eq_linear (A : AbelianScheme (Spec (CommRingCat.of R)))
    (W : DualWitness (quotientBaseChange I A))
    (a : Hom0 (quotientBaseChange I A) (quotientBaseChange I A)) :
    (dual A).quotientDualEndomorphism I W a = quotientDualEndomorphismLinear dual I A W a :=
  rfl

omit [IsLocalRing (R ⧸ I)] in
set_option maxHeartbeats 6000000 in
/-- Pullback of the Poincaré tensors by rational endomorphisms of the reduction
on the first factor equals pullback by the transported dual endomorphisms on
the second factor. -/
theorem poincareTensorOf_dualEndomorphismCompatible :
    (poincareTensorOf dual).DualEndomorphismCompatible I hI := by
  intro A U _ W a
  rw [quotientDualEndomorphism_eq_linear dual I A W a]
  induction a using hom0_inductionOn with
  | tmul q f =>
    rw [← quotientDualEndomorphism_eq_linear dual I A W, quotientDualEndomorphism_tmul dual I A W q f,
      deRhamRationalPullback_tmul, deRhamRationalPullback_tmul]
    have hF : q • deRhamPullbackH1 hI U U f =
        (algebraMap ℚ R q) • deRhamPullbackH1 hI U U f := LinearMap.ext fun _ => rfl
    have hG : q • deRhamPullbackH1 hI (dual A).cover (dual A).cover
        (((dual A).quotientIso I W).hom ≫ W.map P W f ≫ ((dual A).quotientIso I W).inv) =
        (algebraMap ℚ R q) • deRhamPullbackH1 hI (dual A).cover (dual A).cover
          (((dual A).quotientIso I W).hom ≫ W.map P W f ≫ ((dual A).quotientIso I W).inv) :=
      LinearMap.ext fun _ => rfl
    rw [hF, hG, TensorProduct.map_smul_left, TensorProduct.map_smul_right]
    exact congrArg (fun z => (algebraMap ℚ R q) • z)
      (poincareTensorOf_dualEndomorphism_integral dual I hI A U W f)
  | add a b ha hb =>
    rw [(deRhamRationalPullback hI U U).map_add a b,
      (quotientDualEndomorphismLinear dual I A W).map_add a b,
      (deRhamRationalPullback hI (dual A).cover (dual A).cover).map_add,
      TensorProduct.map_add_left, TensorProduct.map_add_right]
    exact congrArg₂ (· + ·) ha hb

omit [IsLocalRing (R ⧸ I)] in
set_option maxHeartbeats 4000000 in
/-- The Poincaré tensor pulled back by a reduced polarization is negated by
interchanging the two factors. -/
theorem poincareTensorOf_polarizationSwap : (poincareTensorOf dual).PolarizationSwap I hI := by
  intro A U _ W lam hp L t
  let g := (dual A).quotientIso I W
  let f : quotientBaseChange I A ⟶ quotientBaseChange I (dual A).abelian := lam ≫ g.inv
  let μ : quotientBaseChange I A ⟶ quotientBaseChange I (dual A).abelian := f + f
  have hμ : μ ≫ ((dual A).witness.baseChangeIso P (quotientBaseMap I) W).hom = 2 • lam := by
    change (lam ≫ g.inv + lam ≫ g.inv) ≫ g.hom = 2 • lam
    rw [Preadditive.add_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id, two_nsmul]
  obtain ⟨iso⟩ := nonempty_swap_poincare_iso P I (dual A).witness W lam hp μ hμ
  have h := tensorMap_deRhamPullbackH1_eq_neg_comm_of_pullbackIso hI U (dual A).cover U U
    (𝟙 _) μ (𝟙 _) μ (productReductionMap (𝟙 _) μ) (swappedProductReductionMap (𝟙 _) μ)
    (productReductionMap_snd _ _) (swappedProductReductionMap_snd _ _)
    (productReductionMap_fstReduction _ _) (productReductionMap_sndReduction _ _)
    (swappedProductReductionMap_fstReduction _ _) (swappedProductReductionMap_sndReduction _ _)
    ((dual A).witness.poincare P) ((LineBundle.forget _).mapIso iso)
    (poincareTensorOf dual A U) (poincareTensorOf_spec dual A U)
  rw [deRhamPullbackH1_id] at h
  have hL : deRhamPullbackH1 hI U (dual A).cover μ = L + L :=
    deRhamPullbackH1_add hI (dual A).cover U f f
  have ht : TensorProduct.map LinearMap.id (deRhamPullbackH1 hI U (dual A).cover μ)
      (poincareTensorOf dual A U) = t + t := by
    rw [hL, TensorProduct.map_add_right]
    rfl
  rw [ht, (TensorProduct.comm R _ _).map_add t t] at h
  have h2 : (2 : R) • (TensorProduct.comm R _ _ t + t) = (2 : R) • 0 := by
    have e : TensorProduct.comm R _ _ t + t + (TensorProduct.comm R _ _ t + t) =
        (TensorProduct.comm R _ _ t + TensorProduct.comm R _ _ t) + (t + t) := by abel
    rw [two_smul, e, h, add_neg_cancel, smul_zero]
  have hu : IsUnit (2 : R) := by
    have h₂ := (IsUnit.mk0 (2 : ℚ) two_ne_zero).map (algebraMap ℚ R)
    rwa [map_ofNat] at h₂
  exact eq_neg_of_add_eq_zero_left ((hu.smul_left_cancel).mp h2)

end Langlands.AbelianScheme.PolarizedFiniteLevel
