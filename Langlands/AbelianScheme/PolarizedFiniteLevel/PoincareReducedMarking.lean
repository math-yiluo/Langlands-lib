import Langlands.AbelianScheme.PoincareProductReduction
import Langlands.AbelianScheme.PolarizedFiniteLevel.Pullback
import Langlands.AlgebraicGeometry.Picard.PolarizationDiagonalMumfordProof
import Langlands.AlgebraicGeometry.Picard.PoincarePointClasses

/-! # Poincaré bundles on reductions under reduced markings and dual endomorphisms -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AffineCechDeRham

variable (P : Prerequisites.{u})

/-- The Poincaré line bundle on `A ×_S A^∨` for the dual given by a witness. -/
abbrev DualWitness.poincare {S : Scheme.{u}} {A : AbelianScheme S} (D : DualWitness A) :
    LineBundle (A.X ⊗ (D.dual P).X).left :=
  poincareOnProduct P.preservation A D.hasDual D.geometry D.inverseBundle D.evaluation
    P.stability P.composition P.unitCoherence P.associativity P.comparison P.symmetry

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The underlying scheme map of the canonical base-change comparison of duals. -/
lemma hom_baseChangeIso_hom {A : AbelianScheme (Spec (CommRingCat.of R))} (D : DualWitness A)
    (W : DualWitness (quotientBaseChange I A)) :
    hom (D.baseChangeIso P (quotientBaseMap I) W).hom =
      (dualSchemeBaseChangeIso P.universality (quotientBaseMap I) A D.hasDual W.hasDual).hom.left :=
  congrArg (fun k => k.left) (dualAbelianBaseChangeIso_hom P.preservation P.stability
    P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.universality
    P.compatibility (quotientBaseMap I) A D.hasDual D.geometry D.inverseBundle D.evaluation
    W.hasDual W.geometry W.inverseBundle W.evaluation)

/-- The Poincaré bundle of `A` at the reduction map of `A ×_R A^∨` is the
Poincaré bundle of the reduction at the two reduced projections, the second
transported to the dual of the reduction. -/
theorem nonempty_poincare_reductionMap {A : AbelianScheme (Spec (CommRingCat.of R))}
    (D : DualWitness A) (W : DualWitness (quotientBaseChange I A))
    {Z : Scheme.{u}} (m : Z ⟶ (A.X ⊗ (D.dual P).X).left)
    (x : Z ⟶ quotientReduction A.X.hom I) (y : Z ⟶ quotientReduction (D.dual P).X.hom I)
    (hx : m ≫ pullback.fst _ _ = x ≫ quotientReductionMap A.X.hom I)
    (hy : m ≫ pullback.snd _ _ = y ≫ quotientReductionMap (D.dual P).X.hom I)
    (hxy : y ≫ pullback.snd (D.dual P).X.hom (quotientBaseMap I) =
      x ≫ pullback.snd A.X.hom (quotientBaseMap I)) :
    Nonempty ((LineBundle.pullback m).obj (D.poincare P) ≅
      poincarePoint (quotientBaseChange I A) W.hasDual x
        (y ≫ (dualSchemeBaseChangeIso P.universality (quotientBaseMap I) A D.hasDual
          W.hasDual).hom.left)
        (by rw [Category.assoc, Over.w]; exact hxy)) := by
  obtain ⟨e⟩ := nonempty_poincarePoint_reduction I P.universality A D.hasDual W.hasDual
    (m ≫ pullback.fst _ _) (m ≫ pullback.snd _ _)
    (by rw [Category.assoc, Category.assoc, pullback.condition]; rfl) x y hx hy hxy
  exact ⟨poincareOnProductPullbackIso P.preservation A D.hasDual D.geometry D.inverseBundle
    D.evaluation P.stability P.composition P.unitCoherence P.associativity P.comparison
    P.symmetry m ≪≫ e⟩

/-- Let `e` be a homomorphism of the reductions of `A'` and `A`, and let `d` be a
homomorphism of the reductions of their duals that becomes the dual of `e` after
the base-change comparisons. Then the reduction of the Poincaré bundle of `A'`
is isomorphic to the pullback of the Poincaré bundle of `A` along the reduced
product map `e × d`. -/
theorem nonempty_marking_poincare_iso {A A' : AbelianScheme (Spec (CommRingCat.of R))}
    (D : DualWitness A) (D' : DualWitness A') (W : DualWitness (quotientBaseChange I A))
    (W' : DualWitness (quotientBaseChange I A'))
    (e : quotientBaseChange I A' ⟶ quotientBaseChange I A)
    (d : quotientBaseChange I (D'.dual P) ⟶ quotientBaseChange I (D.dual P))
    (hd : d ≫ (D.baseChangeIso P (quotientBaseMap I) W).hom ≫ W'.map P W e =
      (D'.baseChangeIso P (quotientBaseMap I) W').hom) :
    Nonempty ((LineBundle.pullback (quotientReductionMap (A'.X ⊗ (D'.dual P).X).hom I)).obj
        (D'.poincare P) ≅
      (LineBundle.pullback (productReductionMap e d ≫
        quotientReductionMap (A.X ⊗ (D.dual P).X).hom I)).obj (D.poincare P)) := by
  let ι := dualSchemeBaseChangeIso P.universality (quotientBaseMap I) A D.hasDual W.hasDual
  let ι' := dualSchemeBaseChangeIso P.universality (quotientBaseMap I) A' D'.hasDual W'.hasDual
  let fD := dualSchemeMap homPicardZeroPullback e W'.hasDual W.hasDual
  have hι : reducedHom d ≫ ι.hom.left ≫ fD.left = ι'.hom.left := by
    rw [← hom_baseChangeIso_hom P I D W, ← hom_baseChangeIso_hom P I D' W']
    exact congrArg hom hd
  obtain ⟨e₁⟩ := nonempty_poincare_reductionMap P I D' W'
    (quotientReductionMap (A'.X ⊗ (D'.dual P).X).hom I)
    (fstReduction A' (D'.dual P) I) (sndReduction A' (D'.dual P) I)
    (reductionMap_fst I _ _).symm (reductionMap_fst I _ _).symm
    ((reductionMap_snd I _ _).trans (reductionMap_snd I _ _).symm)
  obtain ⟨e₂⟩ := nonempty_poincare_reductionMap P I D W
    (productReductionMap e d ≫ quotientReductionMap (A.X ⊗ (D.dual P).X).hom I)
    (fstReduction A' (D'.dual P) I ≫ reducedHom e) (sndReduction A' (D'.dual P) I ≫ reducedHom d)
    (by rw [productReductionMap_reduction, productReductionPoint, pullback.lift_fst,
      Category.assoc])
    (by rw [productReductionMap_reduction, productReductionPoint, pullback.lift_snd,
      Category.assoc])
    (by rw [Category.assoc, reducedHom_snd, reductionMap_snd, Category.assoc, reducedHom_snd,
      reductionMap_snd])
  have hy : (sndReduction A' (D'.dual P) I ≫ reducedHom d ≫ ι.hom.left) ≫
      (dualScheme (quotientBaseChange I A) W.hasDual).hom =
      fstReduction A' (D'.dual P) I ≫ (quotientBaseChange I A').X.hom := by
    have h₁ : reducedHom d ≫ ι.hom.left ≫ (dualScheme (quotientBaseChange I A) W.hasDual).hom =
        pullback.snd (D'.dual P).X.hom (quotientBaseMap I) := by
      rw [Over.w]
      exact reducedHom_snd d
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun k => sndReduction A' (D'.dual P) I ≫ k)
      ((Category.assoc _ _ _).trans h₁)).trans ?_
    exact (reductionMap_snd I _ _).trans (reductionMap_snd I _ _).symm
  obtain ⟨e₃⟩ := nonempty_poincarePoint_dualSchemeMap homPicardZeroPullback e W'.hasDual
    W.hasDual (fstReduction A' (D'.dual P) I)
    (sndReduction A' (D'.dual P) I ≫ reducedHom d ≫ ι.hom.left) hy
  have hy₁ : (sndReduction A' (D'.dual P) I ≫ reducedHom d ≫ ι.hom.left) ≫ fD.left =
      sndReduction A' (D'.dual P) I ≫ ι'.hom.left :=
    (Category.assoc _ _ _).trans (congrArg (fun k => sndReduction A' (D'.dual P) I ≫ k)
      ((Category.assoc _ _ _).trans hι))
  exact ⟨e₁ ≪≫ poincarePointCongr _ _ _ _ rfl hy₁.symm ≪≫ e₃.symm ≪≫
    poincarePointCongr _ _ _ _ rfl (Category.assoc _ _ _).symm ≪≫ e₂.symm⟩

/-- Let `f` be an endomorphism of the reduction of `A`, and let `b` be an
endomorphism of the reduction of its dual that becomes the dual of `f` after the
base-change comparison. Then the pullbacks of the Poincaré bundle of `A` along
the reduced product maps `f × 1` and `1 × b` are isomorphic. -/
theorem nonempty_dualEndomorphism_poincare_iso {A : AbelianScheme (Spec (CommRingCat.of R))}
    (D : DualWitness A) (W : DualWitness (quotientBaseChange I A))
    (f : quotientBaseChange I A ⟶ quotientBaseChange I A)
    (b : quotientBaseChange I (D.dual P) ⟶ quotientBaseChange I (D.dual P))
    (hb : b ≫ (D.baseChangeIso P (quotientBaseMap I) W).hom =
      (D.baseChangeIso P (quotientBaseMap I) W).hom ≫ W.map P W f) :
    Nonempty ((LineBundle.pullback (productReductionMap f (𝟙 _) ≫
        quotientReductionMap (A.X ⊗ (D.dual P).X).hom I)).obj (D.poincare P) ≅
      (LineBundle.pullback (productReductionMap (𝟙 _) b ≫
        quotientReductionMap (A.X ⊗ (D.dual P).X).hom I)).obj (D.poincare P)) := by
  let ι := dualSchemeBaseChangeIso P.universality (quotientBaseMap I) A D.hasDual W.hasDual
  let fD := dualSchemeMap homPicardZeroPullback f W.hasDual W.hasDual
  have hι : reducedHom b ≫ ι.hom.left = ι.hom.left ≫ fD.left := by
    rw [← hom_baseChangeIso_hom P I D W]
    exact congrArg hom hb
  obtain ⟨e₁⟩ := nonempty_poincare_reductionMap P I D W
    (productReductionMap f (𝟙 _) ≫ quotientReductionMap (A.X ⊗ (D.dual P).X).hom I)
    (fstReduction A (D.dual P) I ≫ reducedHom f)
    (sndReduction A (D.dual P) I ≫ reducedHom (𝟙 _))
    (by rw [productReductionMap_reduction, productReductionPoint, pullback.lift_fst,
      Category.assoc])
    (by rw [productReductionMap_reduction, productReductionPoint, pullback.lift_snd,
      Category.assoc])
    (by rw [Category.assoc, reducedHom_snd, reductionMap_snd, Category.assoc, reducedHom_snd,
      reductionMap_snd])
  obtain ⟨e₂⟩ := nonempty_poincare_reductionMap P I D W
    (productReductionMap (𝟙 _) b ≫ quotientReductionMap (A.X ⊗ (D.dual P).X).hom I)
    (fstReduction A (D.dual P) I ≫ reducedHom (𝟙 _))
    (sndReduction A (D.dual P) I ≫ reducedHom b)
    (by rw [productReductionMap_reduction, productReductionPoint, pullback.lift_fst,
      Category.assoc])
    (by rw [productReductionMap_reduction, productReductionPoint, pullback.lift_snd,
      Category.assoc])
    (by rw [Category.assoc, reducedHom_snd, reductionMap_snd, Category.assoc, reducedHom_snd,
      reductionMap_snd])
  have hy : (sndReduction A (D.dual P) I ≫ ι.hom.left) ≫
      (dualScheme (quotientBaseChange I A) W.hasDual).hom =
      fstReduction A (D.dual P) I ≫ (quotientBaseChange I A).X.hom := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun k => sndReduction A (D.dual P) I ≫ k) (Over.w ι.hom)).trans ?_
    exact (reductionMap_snd I _ _).trans (reductionMap_snd I _ _).symm
  obtain ⟨e₃⟩ := nonempty_poincarePoint_dualSchemeMap homPicardZeroPullback f W.hasDual
    W.hasDual (fstReduction A (D.dual P) I) (sndReduction A (D.dual P) I ≫ ι.hom.left) hy
  have hy₁ : (sndReduction A (D.dual P) I ≫ reducedHom (𝟙 _)) ≫ ι.hom.left =
      sndReduction A (D.dual P) I ≫ ι.hom.left :=
    (Category.assoc _ _ _).trans (congrArg (fun k => sndReduction A (D.dual P) I ≫ k)
      (Category.id_comp ι.hom.left))
  have hy₂ : (sndReduction A (D.dual P) I ≫ ι.hom.left) ≫ fD.left =
      (sndReduction A (D.dual P) I ≫ reducedHom b) ≫ ι.hom.left :=
    (Category.assoc _ _ _).trans ((congrArg (fun k => sndReduction A (D.dual P) I ≫ k)
      hι.symm).trans (Category.assoc _ _ _).symm)
  exact ⟨e₁ ≪≫ poincarePointCongr _ _ _ _ rfl hy₁ ≪≫ e₃ ≪≫
    poincarePointCongr _ _ _ _ (Category.comp_id _).symm hy₂ ≪≫ e₂.symm⟩

section Swap

variable {S : Scheme.{u}} [QuasiSeparatedSpace S] {A₀ : AbelianScheme S}

set_option maxHeartbeats 1000000 in
/-- The scheme map of twice a dual-valued homomorphism, into the dual parameter scheme. -/
def twoDualMap (W : DualWitness A₀) (lam : A₀ ⟶ W.dual P) : A₀.X ⟶ dualScheme A₀ W.hasDual :=
  (groupHom (2 • lam)).hom.hom

/-- Twice a polarization has symmetric Poincaré slices at every point: it is the
Mumford map of the diagonal Poincaré pullback. -/
theorem poincareSliceSymmetric_two_smul (W : DualWitness A₀) (lam : A₀ ⟶ W.dual P)
    (hp : W.IsPolarization P lam) {T : Over S} (t : T ⟶ A₀.X) :
    PoincareSliceSymmetric A₀ W.hasDual (twoDualMap P W lam) t := by
  obtain ⟨B, evaluationB, M, evaluation, h⟩ := polarizationDiagonalMumford P.preservation
    P.square P.universality P.composition P.unitCoherence P.associativity P.comparison
    P.symmetry P.stability S A₀ W.hasDual W.geometry W.inverseBundle W.evaluation lam hp
  exact (congrArg (fun g => PoincareSliceSymmetric A₀ W.hasDual g t) h).mp
    (poincareSliceSymmetric_mumfordSchemeMap P.preservation A₀ _ B evaluationB M evaluation
      P.square W.hasDual t)

/-- For twice a polarization `f`, the Poincaré bundle at `(x, f y)` is isomorphic to
the Poincaré bundle at `(y, f x)`. -/
theorem nonempty_poincarePoint_two_smul_swap (W : DualWitness A₀) (lam : A₀ ⟶ W.dual P)
    (hp : W.IsPolarization P lam) {Z : Scheme.{u}} (x y : Z ⟶ A₀.X.left)
    (hxy : x ≫ A₀.X.hom = y ≫ A₀.X.hom) :
    Nonempty (poincarePoint A₀ W.hasDual x (y ≫ (twoDualMap P W lam).left)
        ((Category.assoc _ _ _).trans ((congrArg (fun k => y ≫ k)
          (Over.w (twoDualMap P W lam))).trans hxy.symm)) ≅
      poincarePoint A₀ W.hasDual y (x ≫ (twoDualMap P W lam).left)
        ((Category.assoc _ _ _).trans ((congrArg (fun k => x ≫ k)
          (Over.w (twoDualMap P W lam))).trans hxy))) := by
  obtain ⟨e⟩ := poincareSliceSymmetric_two_smul P W lam hp (𝟙 A₀.X)
  let f := twoDualMap P W lam
  let φ : Z ⟶ (relativeOver A₀ A₀.X).left := pullback.lift y x hxy.symm
  have w₁ : φ ≫ (pairOver A₀ (relativeFst A₀ A₀.X ≫ 𝟙 A₀.X ≫ f) (relativeSnd A₀ A₀.X)).left =
      pullback.lift (y ≫ f.left) x
        ((Category.assoc _ _ _).trans ((congrArg (fun k => y ≫ k) (Over.w f)).trans
          hxy.symm)) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pairOver_left, pullback.lift_fst, pullback.lift_fst]
      simp only [Over.comp_left, Category.id_comp, relativeFst_left]
      rw [← Category.assoc, pullback.lift_fst]
    · rw [Category.assoc, pairOver_left, pullback.lift_snd, pullback.lift_snd, relativeSnd_left,
        pullback.lift_snd]
  have w₂ : φ ≫ (pairOver A₀ (relativeSnd A₀ A₀.X ≫ f) (relativeFst A₀ A₀.X ≫ 𝟙 A₀.X)).left =
      pullback.lift (x ≫ f.left) y
        ((Category.assoc _ _ _).trans ((congrArg (fun k => x ≫ k) (Over.w f)).trans hxy)) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pairOver_left, pullback.lift_fst, pullback.lift_fst]
      simp only [Over.comp_left, relativeSnd_left]
      rw [← Category.assoc, pullback.lift_snd]
    · rw [Category.assoc, pairOver_left, pullback.lift_snd, pullback.lift_snd]
      simp only [Category.comp_id, relativeFst_left]
      rw [pullback.lift_fst]
  exact ⟨(LineBundle.pullbackCompEqIso φ _ w₁ _).symm ≪≫ (LineBundle.pullback φ).mapIso e ≪≫
    LineBundle.pullbackCompEqIso φ _ w₂ _⟩

/-- For a reduced homomorphism `μ` from `A` to its dual which becomes twice a
polarization after the base-change comparison, the pullbacks of the Poincaré
bundle along the reduced maps `1 × μ` and `(x, y) ↦ (y, μ x)` are isomorphic. -/
theorem nonempty_swap_poincare_iso {A : AbelianScheme (Spec (CommRingCat.of R))}
    (D : DualWitness A) (W : DualWitness (quotientBaseChange I A))
    (lam : quotientBaseChange I A ⟶ W.dual P) (hp : W.IsPolarization P lam)
    (μ : quotientBaseChange I A ⟶ quotientBaseChange I (D.dual P))
    (hμ : μ ≫ (D.baseChangeIso P (quotientBaseMap I) W).hom = 2 • lam) :
    Nonempty ((LineBundle.pullback (productReductionMap (𝟙 _) μ ≫
        quotientReductionMap (A.X ⊗ (D.dual P).X).hom I)).obj (D.poincare P) ≅
      (LineBundle.pullback (swappedProductReductionMap (𝟙 _) μ ≫
        quotientReductionMap (A.X ⊗ (D.dual P).X).hom I)).obj (D.poincare P)) := by
  let ι := dualSchemeBaseChangeIso P.universality (quotientBaseMap I) A D.hasDual W.hasDual
  have hμι : reducedHom μ ≫ ι.hom.left = (twoDualMap P W lam).left := by
    rw [← hom_baseChangeIso_hom P I D W]
    exact congrArg hom hμ
  obtain ⟨e₁⟩ := nonempty_poincare_reductionMap P I D W
    (productReductionMap (𝟙 _) μ ≫ quotientReductionMap (A.X ⊗ (D.dual P).X).hom I)
    (fstReduction A A I ≫ reducedHom (𝟙 _)) (sndReduction A A I ≫ reducedHom μ)
    (by rw [productReductionMap_reduction, productReductionPoint, pullback.lift_fst,
      Category.assoc])
    (by rw [productReductionMap_reduction, productReductionPoint, pullback.lift_snd,
      Category.assoc])
    (by rw [Category.assoc, reducedHom_snd, reductionMap_snd, Category.assoc, reducedHom_snd,
      reductionMap_snd])
  obtain ⟨e₂⟩ := nonempty_poincare_reductionMap P I D W
    (swappedProductReductionMap (𝟙 _) μ ≫ quotientReductionMap (A.X ⊗ (D.dual P).X).hom I)
    (sndReduction A A I ≫ reducedHom (𝟙 _)) (fstReduction A A I ≫ reducedHom μ)
    (by rw [swappedProductReductionMap_reduction, swappedProductReductionPoint,
      pullback.lift_fst, Category.assoc])
    (by rw [swappedProductReductionMap_reduction, swappedProductReductionPoint,
      pullback.lift_snd, Category.assoc])
    (by rw [Category.assoc, reducedHom_snd, reductionMap_snd, Category.assoc, reducedHom_snd,
      reductionMap_snd])
  have hxy : fstReduction A A I ≫ (quotientBaseChange I A).X.hom =
      sndReduction A A I ≫ (quotientBaseChange I A).X.hom :=
    (reductionMap_snd I _ _).trans (reductionMap_snd I _ _).symm
  obtain ⟨e₃⟩ := nonempty_poincarePoint_two_smul_swap P W lam hp (fstReduction A A I)
    (sndReduction A A I) hxy
  have hy₁ : (sndReduction A A I ≫ reducedHom μ) ≫ ι.hom.left =
      sndReduction A A I ≫ (twoDualMap P W lam).left :=
    (Category.assoc _ _ _).trans (congrArg (fun k => sndReduction A A I ≫ k) hμι)
  have hy₂ : (fstReduction A A I ≫ reducedHom μ) ≫ ι.hom.left =
      fstReduction A A I ≫ (twoDualMap P W lam).left :=
    (Category.assoc _ _ _).trans (congrArg (fun k => fstReduction A A I ≫ k) hμι)
  exact ⟨e₁ ≪≫ poincarePointCongr _ _ _ _ (Category.comp_id _) hy₁ ≪≫ e₃ ≪≫
    poincarePointCongr _ _ _ _ (Category.comp_id _).symm hy₂.symm ≪≫ e₂.symm⟩

end Swap

end Langlands.AbelianScheme.PolarizedFiniteLevel
