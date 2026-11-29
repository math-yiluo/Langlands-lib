import Langlands.Representation.Exponents.LeviSupercuspidalAssociationHomReduction
import Langlands.GroupScheme.Rational.ParabolicLeviRealization
import Langlands.GroupScheme.Dynamic.ClosedSubgroup
import Langlands.GroupScheme.Dynamic.LimitMap
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Dynamic.GeometricUnipotentRadicalProof
import Langlands.Representation.Exponents.LeviNormalizerBridge
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.NormalizerParabolicPoints
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup

/-! # Products of points of two parabolics with a common Levi that normalize the Levi -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The points of a cocharacter lie in its own dynamic centralizer. -/
theorem cocharacter_point_mem_centralizer (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    {T : Over (Spec (CommRingCat.of k))} (s : T ⟶ (Gm (Spec (CommRingCat.of k))).X) :
    s ≫ χ.hom.hom ∈ (Dynamic.centralizer χ).carrier T := by
  rw [Dynamic.mem_centralizer, Dynamic.orbit]
  have hc : Commute (snd T (Gm (Spec (CommRingCat.of k))).X ≫ χ.hom.hom)
      (fst T (Gm (Spec (CommRingCat.of k))).X ≫ s ≫ χ.hom.hom) := by
    rw [← Category.assoc (fst _ _) s]
    change (snd _ _ ≫ χ.hom.hom) * ((fst _ _ ≫ s) ≫ χ.hom.hom) =
      ((fst _ _ ≫ s) ≫ χ.hom.hom) * (snd _ _ ≫ χ.hom.hom)
    rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]
  rw [hc.eq, mul_inv_cancel_right]

/-- A point of a parabolic that normalizes a rational Levi of it lies in that Levi. The
proof realizes the parabolic and Levi by one cocharacter, factors that cocharacter
through the split component of the Levi, and uses that a torus-normalizing point of a
dynamic parabolic centralizes the cocharacter. -/
theorem mem_pointImage_levi_of_mem_parabolic_of_normalizes
    (hG : IsConnectedReductive G) {P M : GroupScheme (Spec (CommRingCat.of k))}
    {p : P ⟶ G} {l : M ⟶ P} (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    {y : rationalPoints G} (hy : y ∈ pointImage p) (σ : M ≅ M)
    (hσ : σ.hom ≫ l ≫ p = l ≫ p ≫ (G.innerIso y).hom) :
    y ∈ pointImage (l ≫ p) := by
  have := hG.isAffineHom
  obtain ⟨χ, hPχ, hMχ⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi parabolicDynamic
    dynamicGeometricUnipotentRadical hG hp hl
  have hM := hl.isConnectedReductive
  have := hM.isAffineHom
  obtain ⟨A, a, ha⟩ := (splitComponentStatement k M hM).1
  have hjc : IsClosedSubgroup (l ≫ p) := hl.isClosedSubgroup.comp hp.isClosedSubgroup
  have : IsClosedImmersion (l ≫ p).hom.hom.left := hjc
  have hj : (Dynamic.centralizer χ).IsRepresentedBy (l ≫ p) :=
    ⟨Over.mono_of_mono_left _, hMχ⟩
  obtain ⟨ν, hν⟩ := ha.exists_cocharacter_factor_of_dynamicCentralizer χ hj
  have hσ' : σ.hom ≫ (l ≫ p) = (l ≫ p) ≫ (G.innerIso y).hom := by
    simpa only [Category.assoc] using hσ
  have hn : y ∈ normalizerPoints (a ≫ l ≫ p) :=
    ⟨_, ha.isNormalizingPoint_of_normalizes hσ'⟩
  have hsub : IsSplitSubtorus (a ≫ l ≫ p) := ha.1.1.comp hjc
  have hpar : y ∈ (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ a ≫ l ≫ p)).carrier
      (Over.mk (𝟙 _)) := by
    rw [hν, ← hPχ]
    exact hy
  have hcen := hsub.mem_centralizer_of_mem_parabolic ν hn hpar
  rw [hν, ← hMχ] at hcen
  exact hcen

/-- A morphism into the base point `Over.mk (𝟙 _)` is the structure morphism, so
composing a base point with it gives the constant family. -/
theorem comp_eq_constantPoint {T : Over (Spec (CommRingCat.of k))}
    (c : T ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))) (g : rationalPoints G) :
    c ≫ g = G.constantPoint g T := by
  unfold constantPoint
  congr 1
  apply Over.OverMorphism.ext
  simpa using c.w

/-- Let `P` and `P'` be actual parabolics with a common rational Levi `M → G`. If
`a ∈ P(k)`, `b ∈ P'(k)` and `a * b` normalizes `M`, then `a * b ∈ P'(k)`. The proof takes
a cocharacter `χ` realizing `P` and `M`. The `𝔾_m`-point `a⁻¹ χ(t) a χ(t)⁻¹` lies in
`P'` because `a = (a b) b⁻¹`, `a b` normalizes `M` and `χ` has values in `M ⊆ P'`. Its
extension to `𝔸¹`, built from the orbit extension of `a`, therefore lies in the closed
subgroup `P'`; at zero it gives `a⁻¹ a₀ ∈ P'(k)`, where the limit `a₀` lies in `M`. -/
theorem mul_mem_pointImage_of_normalizes
    (hG : IsConnectedReductive G) {P M P' : GroupScheme (Spec (CommRingCat.of k))}
    {p : P ⟶ G} {l : M ⟶ P} {p' : P' ⟶ G} {l' : M ⟶ P'}
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hp' : IsParabolicSubgroup p') (hll : l' ≫ p' = l ≫ p)
    {a b : rationalPoints G} (ha : a ∈ pointImage p) (hb : b ∈ pointImage p')
    (σ : M ≅ M) (hσ : σ.hom ≫ l ≫ p = l ≫ p ≫ (G.innerIso (a * b)).hom) :
    a * b ∈ pointImage p' := by
  have := hG.isAffineHom
  have : IsSeparated G.X.hom := hG.isSeparated
  obtain ⟨χ, hPχ, hMχ⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical hG hp hl
  let T0 : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)
  have hMP' : SubgroupFunctor.range (l ≫ p) ≤ SubgroupFunctor.range p' := by
    rw [← hll]
    exact SubgroupFunctor.range_le_of_factor l' rfl
  have hσinv : σ.inv ≫ (l ≫ p) = (l ≫ p) ≫ (G.innerIso (a * b)⁻¹).hom :=
    inv_comp_eq_comp_innerIso_inv (l ≫ p) (l ≫ p) σ (a * b)
      (by simpa only [Category.assoc] using hσ)
  -- Conjugation by `(a * b)⁻¹` preserves the points of `M`.
  have hconj : ∀ (V : Over (Spec (CommRingCat.of k))) (x : V ⟶ G.X),
      x ∈ (SubgroupFunctor.range (l ≫ p)).carrier V →
      (G.constantPoint (a * b) V)⁻¹ * x * G.constantPoint (a * b) V ∈
        (SubgroupFunctor.range (l ≫ p)).carrier V := by
    intro V x hx
    obtain ⟨x₀, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    refine SubgroupFunctor.mem_range.mpr ⟨x₀ ≫ σ.inv.hom.hom, ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, hσinv, Grp.comp_hom_hom, ← Category.assoc,
      comp_innerIso_hom, constantPoint_inv, inv_inv]
  have haP : a ∈ (Dynamic.parabolic χ).carrier T0 := by
    rw [← hPχ]
    exact ha
  obtain ⟨e, he, he0⟩ := Dynamic.hasLimit_limit χ ⟨a, haP⟩
  have ha₀ : Dynamic.limit χ ⟨a, haP⟩ ∈ (SubgroupFunctor.range (l ≫ p)).carrier T0 := by
    rw [hMχ]
    exact Dynamic.limit_mem_centralizer χ ⟨a, haP⟩
  -- The `𝔾_m`-point `a⁻¹ χ(t) a χ(t)⁻¹` lies in `P'`.
  have hτ : snd T0 (Gm (Spec (CommRingCat.of k))).X ≫ χ.hom.hom ∈
      (SubgroupFunctor.range (l ≫ p)).carrier (T0 ⊗ (Gm (Spec (CommRingCat.of k))).X) := by
    rw [hMχ]
    exact cocharacter_point_mem_centralizer χ _
  have hβ : fst T0 (Gm (Spec (CommRingCat.of k))).X ≫ b ∈
      (SubgroupFunctor.range p').carrier (T0 ⊗ (Gm (Spec (CommRingCat.of k))).X) :=
    (SubgroupFunctor.range p').comp_mem _ hb
  have hfa : fst T0 (Gm (Spec (CommRingCat.of k))).X ≫ a =
      G.constantPoint (a * b) _ * (fst T0 (Gm (Spec (CommRingCat.of k))).X ≫ b)⁻¹ := by
    rw [← comp_eq_constantPoint (fst T0 _) (a * b), ← GrpObj.comp_inv, ← MonObj.comp_mul,
      mul_inv_cancel_right]
  have hw : (fst T0 (Gm (Spec (CommRingCat.of k))).X ≫ a)⁻¹ * Dynamic.orbit χ a ∈
      (SubgroupFunctor.range p').carrier (T0 ⊗ (Gm (Spec (CommRingCat.of k))).X) := by
    rw [Dynamic.orbit, hfa]
    set c := G.constantPoint (a * b) (T0 ⊗ (Gm (Spec (CommRingCat.of k))).X)
    set β := fst T0 (Gm (Spec (CommRingCat.of k))).X ≫ b
    set τ := snd T0 (Gm (Spec (CommRingCat.of k))).X ≫ χ.hom.hom
    have key : (c * β⁻¹)⁻¹ * (τ * (c * β⁻¹) * τ⁻¹) = β * (c⁻¹ * τ * c) * β⁻¹ * τ⁻¹ := by
      group
    rw [key]
    exact mul_mem (mul_mem (mul_mem hβ (hMP' _ (hconj _ _ hτ))) (inv_mem hβ))
      (inv_mem (hMP' _ hτ))
  obtain ⟨kk, hkk⟩ := SubgroupFunctor.mem_range.mp hw
  have hE : T0 ◁ AffineLine.unitInclusion (Spec (CommRingCat.of k)) ≫
      ((fst T0 (AffineLine.scheme (Spec (CommRingCat.of k))) ≫ a)⁻¹ * e) =
      (fst T0 (Gm (Spec (CommRingCat.of k))).X ≫ a)⁻¹ * Dynamic.orbit χ a := by
    rw [MonObj.comp_mul, GrpObj.comp_inv, whiskerLeft_fst_assoc, he]
  have : IsClosedImmersion p'.hom.hom.left := hp'.isClosedSubgroup
  obtain ⟨E', hE'⟩ := AffineLine.exists_lift_of_unitInclusion p'.hom.hom
    ((fst T0 (AffineLine.scheme (Spec (CommRingCat.of k))) ≫ a)⁻¹ * e) kk
    (by rw [hkk, hE])
  have h0 : Dynamic.evalZero
      ((fst T0 (AffineLine.scheme (Spec (CommRingCat.of k))) ≫ a)⁻¹ * e) ∈
        (SubgroupFunctor.range p').carrier T0 :=
    SubgroupFunctor.mem_range.mpr ⟨Dynamic.evalZero E', by
      rw [Dynamic.evalZero, Dynamic.evalZero, Category.assoc, hE']⟩
  rw [Dynamic.evalZero_mul, Dynamic.evalZero_inv, Dynamic.evalZero_fst, he0] at h0
  have haa : a ∈ (SubgroupFunctor.range p').carrier T0 := by
    have h1 := mul_mem h0 (inv_mem (hMP' _ ha₀))
    rw [mul_inv_cancel_right] at h1
    simpa using inv_mem h1
  exact mul_mem haa hb

/-- `RepresentedSameLeviNormalizerStatement` holds: for two actual parabolics with a
common rational Levi `M`, a product `a * b` of a point of each that normalizes `M` lies
in `M(k)`. -/
theorem representedSameLeviNormalizer : RepresentedSameLeviNormalizerStatement.{u} := by
  intro k _ G hG P M P' p l p' l' hp hl hp' hl' hll a b ha hb σ hσ
  have hy := mul_mem_pointImage_of_normalizes hG hp hl hp' hll ha hb σ hσ
  have hσ' : σ.hom ≫ l' ≫ p' = l' ≫ p' ≫ (G.innerIso (a * b)).hom := by
    simpa only [← Category.assoc, ← hll] using hσ
  have := mem_pointImage_levi_of_mem_parabolic_of_normalizes hG hp' hl' hy σ hσ'
  simpa only [hll] using this

/-- Renard VI.5.4, (i) ⇒ (ii), from the VI.5.3 (iii) filtration. -/
theorem leviSupercuspidalAssociationHom_of_filtration
    (hfilt : LeviJacquetInductionSupercuspidalFiltrationStatement.{u, v}) :
    LeviSupercuspidalAssociationHomStatement.{u, v} :=
  leviSupercuspidalAssociationHom_of_inputs hfilt representedSameLeviNormalizer

end Langlands.Aubert.General.RepresentedParabolic
