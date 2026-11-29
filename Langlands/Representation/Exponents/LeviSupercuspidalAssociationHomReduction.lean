import Langlands.GroupScheme.Rational.StandardParabolicOrderProof
import Langlands.Representation.Aubert.General.IrreducibleAdmissibleOfDatum
import Langlands.Representation.Aubert.General.RationalJacquetCartanDatum
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationReduction
import Langlands.Representation.Exponents.LeviJacquetInductionSupercuspidalFiltrationStatement
import Langlands.Representation.Exponents.LeviJacquetConstituentHomReduction
import Langlands.Representation.Exponents.LeviConjugateEmbedding
import Langlands.Representation.Smooth.Admissibility.Extension
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # Association gives a nonzero intertwiner from the Jacquet filtration -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- Two actual rational parabolics `P` and `P'` of `G` with the same Levi subgroup
`M → G`: a product `a * b` of a point of `P` and a point of `P'` that normalizes `M`
(conjugation by it restricts to an automorphism of `M`) is a point of `M`. -/
def RepresentedSameLeviNormalizerStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k))),
    IsConnectedReductive G →
    ∀ (P M P' : GroupScheme (Spec (CommRingCat.of k)))
      (p : P ⟶ G) (l : M ⟶ P) (p' : P' ⟶ G) (l' : M ⟶ P'),
      IsParabolicSubgroup p → IsRationalLeviSubgroup l →
      IsParabolicSubgroup p' → IsRationalLeviSubgroup l' →
      l' ≫ p' = l ≫ p →
      ∀ (a b : rationalPoints G), a ∈ pointImage p → b ∈ pointImage p' →
      ∀ σ : M ≅ M, σ.hom ≫ l ≫ p = l ≫ p ≫ (G.innerIso (a * b)).hom →
        a * b ∈ pointImage (l ≫ p)

section Coefficients

variable {k : Type u} [Field k] {G M M' : GroupScheme (Spec (CommRingCat.of k))}

/-- The point map of a subgroup map followed by an inner automorphism. -/
theorem rationalPoints_map_comp_innerIso {H : GroupScheme (Spec (CommRingCat.of k))}
    (j : H ⟶ G) (z : rationalPoints G) (y : rationalPoints H) :
    rationalPoints.map (j ≫ (G.innerIso z).hom) y = z * rationalPoints.map j y * z⁻¹ := by
  rw [pointMap_comp_apply, rationalPoints_map_innerIso]
  rfl

/-- An association equation for `φ` at `g` gives one for `φ⁻¹` at `g⁻¹`. -/
theorem inv_comp_eq_comp_innerIso_inv (jM : M ⟶ G) (jM' : M' ⟶ G) (φ : M ≅ M')
    (g : rationalPoints G) (hφ : φ.hom ≫ jM' = jM ≫ (G.innerIso g).hom) :
    φ.inv ≫ jM = jM' ≫ (G.innerIso g⁻¹).hom := by
  rw [← cancel_epi φ.hom, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
    ← Category.assoc, hφ, Category.assoc, ← innerIso_mul_hom, inv_mul_cancel,
    innerIso_one_hom, Category.comp_id]

/-- The point map of a closed subgroup is injective. -/
theorem rationalPoints_map_injective_of_isClosedSubgroup {H : GroupScheme (Spec (CommRingCat.of k))}
    {j : H ⟶ G} (hj : IsClosedSubgroup j) : Function.Injective (rationalPoints.map j) := by
  have : IsClosedImmersion j.hom.hom.left := hj
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  intro x y hxy
  exact (cancel_mono j.hom.hom).1 hxy

/-- If `ψ` and `φ⁻¹` are conjugations `M' → M` by `z` and by `g⁻¹`, and `z * g` is the
image of `m`, then `m⁻¹ ψ(y) = φ⁻¹(y) m⁻¹` for every point `y` of `M'`. -/
theorem normalizer_point_identity (jM : M ⟶ G) (jM' : M' ⟶ G)
    (hinj : Function.Injective (rationalPoints.map jM))
    (ψ : M' ≅ M) (z : rationalPoints G) (hψ : ψ.hom ≫ jM = jM' ≫ (G.innerIso z).hom)
    (φ : M ≅ M') (g : rationalPoints G) (hφ : φ.hom ≫ jM' = jM ≫ (G.innerIso g).hom)
    (m : rationalPoints M) (hm : rationalPoints.map jM m = z * g) (y : rationalPoints M') :
    m⁻¹ * rationalPoints.map ψ.hom y = rationalPoints.map φ.inv y * m⁻¹ := by
  have hφinv := inv_comp_eq_comp_innerIso_inv jM jM' φ g hφ
  apply hinj
  rw [map_mul, map_mul, map_inv, hm, ← pointMap_comp_apply, ← pointMap_comp_apply,
    hψ, hφinv, rationalPoints_map_comp_innerIso, rationalPoints_map_comp_innerIso]
  group

variable {V : Type*} {W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The coefficient equivalence `v ↦ T (ρ(m⁻¹) v)` identifies the conjugate of `ρ`
by `ψ` with `σ`, when `T` intertwines `ρ` with `σ ∘ φ` and `m⁻¹ ψ(y) = φ⁻¹(y) m⁻¹`. -/
def normalizerCoefficientEquiv (ρ : Representation ℂ (rationalPoints M) V)
    (σ : Representation ℂ (rationalPoints M') W)
    (φ : M ≅ M') (T : V ≃ₗ[ℂ] W)
    (hT : ∀ (m : rationalPoints M) (x : V),
      T (ρ m x) = σ (rationalPoints.map φ.hom m) (T x))
    (f : rationalPoints M' →* rationalPoints M) (m : rationalPoints M)
    (hf : ∀ y, m⁻¹ * f y = rationalPoints.map φ.inv y * m⁻¹) :
    Representation.Equiv (ρ.comp f) σ :=
  let e : V ≃ₗ[ℂ] W :=
    { toFun := fun x => T (ρ m⁻¹ x)
      invFun := fun w => ρ m (T.symm w)
      left_inv := fun x => by simp
      right_inv := fun w => by simp
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  Representation.Equiv.mk e (fun y => by
    refine LinearMap.ext fun x => ?_
    change T (ρ m⁻¹ (ρ (f y) x)) = σ y (T (ρ m⁻¹ x))
    have hy : σ y = σ (rationalPoints.map φ.hom (rationalPoints.map φ.inv y)) := by
      rw [← pointMap_comp_apply, Iso.inv_hom_id]
      rfl
    rw [hy, ← hT, ← Module.End.mul_apply, ← map_mul, hf, map_mul, Module.End.mul_apply])

end Coefficients

/-- Renard VI.5.4, (i) ⇒ (ii), from VI.5.3 (iii) and the same-Levi normalizer
statement. The double coset of `g⁻¹` carries a graded piece of `r_{P'} i_P ρ`
equivalent to `ρ'`. It is realized as a quotient of the Jacquet module, giving
a nonzero intertwiner by Frobenius reciprocity. -/
theorem leviSupercuspidalAssociationHom_of_inputs
    (hfilt : LeviJacquetInductionSupercuspidalFiltrationStatement.{u, v})
    (hnorm : RepresentedSameLeviNormalizerStatement.{u}) :
    LeviSupercuspidalAssociationHomStatement.{u, v} := by
  intro k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P M N P' M' N' p l r hp hl hr hmul p' l' r' hp' hl' hr' hmul'
  have := hl.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  have := hl'.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M') := leviPointTopology l' hl'
  have := leviPoints_locallyCompactSpace p' l' hp' hl'
  have := leviPoints_nonarchimedeanGroup p' l' hp' hl'
  intro ρ ρ' hρ hρsc hρ' hρ'sc ⟨g, φ, hφ, T, hT⟩
  obtain ⟨⟨m, c, z, φz, e, hz, hφz, he, s, hs⟩, -⟩ :=
    hfilt k G hG P M N P' M' N' p l r hp hl hr hmul p' l' r' hp' hl' hr' hmul'
      ⟨g, φ, hφ⟩ ρ hρsc
  have hφinv := inv_comp_eq_comp_innerIso_inv (l ≫ p) (l' ≫ p') φ g
    (by simpa only [Category.assoc] using hφ)
  have hx0 : ∃ (w : rationalPoints G) (ψ : M' ≅ M),
      DoubleCoset.mk (pointImage p) (pointImage p') w =
        DoubleCoset.mk (pointImage p) (pointImage p') g⁻¹ ∧
      ψ.hom ≫ l ≫ p = l' ≫ p' ≫ (G.innerIso w).hom :=
    ⟨g⁻¹, φ.symm, rfl, by simpa only [Category.assoc, Iso.symm_hom] using hφinv⟩
  let j := c.symm ⟨_, hx0⟩
  have hzj : DoubleCoset.mk (pointImage p) (pointImage p') g⁻¹ =
      DoubleCoset.mk (pointImage p) (pointImage p') (z j) := by
    rw [hz j]
    simp only [j, Equiv.apply_symm_apply]
  obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.eq.mp hzj
  -- The conjugate of `P'` by `g⁻¹` has Levi subgroup exactly `l ≫ p`.
  have hlev : (φ.hom ≫ l') ≫ (p' ≫ (G.innerIso g⁻¹).hom) = l ≫ p := by
    calc (φ.hom ≫ l') ≫ (p' ≫ (G.innerIso g⁻¹).hom)
        = (φ.hom ≫ l' ≫ p') ≫ (G.innerIso g⁻¹).hom := by simp only [Category.assoc]
      _ = (l ≫ p ≫ (G.innerIso g).hom) ≫ (G.innerIso g⁻¹).hom := by rw [hφ]
      _ = l ≫ p := by
        simp only [Category.assoc, ← innerIso_mul_hom, inv_mul_cancel, innerIso_one_hom,
          Category.comp_id]
  have hbmem : g⁻¹ * b * g ∈ pointImage (p' ≫ (G.innerIso g⁻¹).hom) := by
    rw [mem_pointImage_comp_innerIso]
    simpa [mul_assoc] using hb
  have hnormeq : (φ ≪≫ φz j).hom ≫ l ≫ p =
      l ≫ p ≫ (G.innerIso (a * (g⁻¹ * b * g))).hom := by
    have hprod : a * (g⁻¹ * b * g) = z j * g := by rw [hab]; group
    rw [hprod, innerIso_mul_hom, Iso.trans_hom, Category.assoc, hφz j]
    simp only [← Category.assoc]
    rw [show (φ.hom ≫ l') ≫ p' = (l ≫ p) ≫ (G.innerIso g).hom by
      simpa only [Category.assoc] using hφ]
  have hy := hnorm k G hG P M P' p l (p' ≫ (G.innerIso g⁻¹).hom) (φ.hom ≫ l') hp hl
    (hp'.comp_iso _) (hl'.iso_comp φ) hlev a (g⁻¹ * b * g) ha hbmem (φ ≪≫ φz j) hnormeq
  rw [show a * (g⁻¹ * b * g) = z j * g by rw [hab]; group] at hy
  obtain ⟨mm, hmm⟩ := hy
  have hpt : ∀ y, mm⁻¹ * (e j).toMonoidHom y = rationalPoints.map φ.inv y * mm⁻¹ := by
    intro y
    change mm⁻¹ * e j y = _
    rw [he j]
    exact normalizer_point_identity (l ≫ p) (l' ≫ p')
      (rationalPoints_map_injective_of_isClosedSubgroup
        (hl.isClosedSubgroup.comp hp.isClosedSubgroup))
      (φz j) (z j) (by simpa only [Category.assoc] using hφz j) φ g
      (by simpa only [Category.assoc] using hφ) mm hmm y
  let E2 : Representation.Equiv ((SmoothRep.pullback (e j) ρ).representation)
      ρ'.representation :=
    normalizerCoefficientEquiv ρ.representation ρ'.representation φ T hT
      (e j).toMonoidHom mm hpt
  have hadmρ : ρ.IsAdmissible :=
    rationalPointsIrreducibleAdmissible_of_jacquetCartanDatum
      (rationalPointsJacquetCartanDatum_of BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence
        standardCocharacter standardParabolicOrder)
      k M hl.isConnectedReductive ρ hρ
  have hadm : ((leviJacquetFunctor p' l' r' hp' hr' hl' hmul').obj
      ((leviInductionFunctor p l r hp hr hl hmul).obj ρ)).IsAdmissible := by
    refine Langlands.isAdmissible_of_objectRepFiltration s
      ((leviJacquetFunctor p' l' r' hp' hr' hl' hmul').obj
        ((leviInductionFunctor p l r hp hr hl hmul).obj ρ)).isSmooth (fun i => ?_)
    exact Langlands.isAdmissible_of_equiv (hs i).some.symm
      (Langlands.isAdmissible_comp_continuousMulEquiv ρ.representation (e i) hadmρ)
  obtain ⟨f, x, hfx⟩ := exists_nonzeroIntertwiner_to_leviInduction_of_graded_equiv
    hG p' l' r' hp' hl' hr' hmul' ((leviInductionFunctor p l r hp hr hl hmul).obj ρ)
    ρ' hρ' hρ'sc hadm m s j ((hs j).some.trans E2)
  exact ⟨SmoothRep.ofHom f, x, by simpa using hfx⟩

end Langlands.Aubert.General.RepresentedParabolic
