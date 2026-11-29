import Langlands.Representation.Exponents.ExactFamilyLengthTwoMatching
import Langlands.Representation.Exponents.LeviInductionConjugation
import Langlands.Representation.Exponents.RepresentedSameLeviNormalizerProof
import Langlands.Representation.Exponents.LeviSupercuspidalInductionFiniteLengthReduction
import Langlands.Representation.Exponents.LeviJacquetInductionSupercuspidalFiltrationStatement
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.GroupScheme.Rational.ParabolicNormalizerProof
import Langlands.GroupScheme.Rational.RationalLeviConjugacyProof
import Langlands.GroupScheme.Rational.ParabolicAmbientTransport
import Langlands.Representation.Exponents.LeviSupercuspidalInductionDetection

/-! # Supercuspidal induction from a Levi with at most two parabolic ranges

The maximal-Levi step of Renard VI.5.4 (i) ⇒ (iii), for a Levi `M` of `G` such that every
actual parabolic of `G` with Levi embedding `M → G` has the range of one of two given
parabolics `P` and `P'`. Their subgroup-functor ranges may coincide.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

section Points

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

/-- Precomposition with an isomorphism does not change the range. -/
theorem range_iso_comp {H H' : GroupScheme (Spec (CommRingCat.of k))} (e : H' ≅ H)
    (j : H ⟶ G) : SubgroupFunctor.range (e.hom ≫ j) = SubgroupFunctor.range j :=
  le_antisymm (SubgroupFunctor.range_le_of_factor e.hom rfl)
    (SubgroupFunctor.range_le_of_factor e.inv (by simp))

/-- Conjugating twice. -/
theorem range_comp_innerIso_comp_innerIso {H : GroupScheme (Spec (CommRingCat.of k))}
    (j : H ⟶ G) (g h : rationalPoints G) :
    SubgroupFunctor.range ((j ≫ (G.innerIso g).hom) ≫ (G.innerIso h).hom) =
      SubgroupFunctor.range (j ≫ (G.innerIso (h * g)).hom) := by
  rw [innerIso_mul_hom, Category.assoc]

/-- A rational point whose conjugation preserves the range of a parabolic lies in it
(the parabolic is its own normalizer). -/
theorem mem_pointImage_of_range_comp_innerIso_eq (hG : IsConnectedReductive G)
    {Q : GroupScheme (Spec (CommRingCat.of k))} {q : Q ⟶ G} (hq : IsParabolicSubgroup q)
    {g : rationalPoints G}
    (h : SubgroupFunctor.range (q ≫ (G.innerIso g).hom) = SubgroupFunctor.range q) :
    g ∈ pointImage q := by
  have hN := parabolicSelfNormalizer k G hG Q q hq
  rw [pointImage_eq_range_carrier, ← hN]
  intro V a x hx
  rw [comp_eq_constantPoint a g]
  constructor
  · rw [← h]
    obtain ⟨x₀, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    refine SubgroupFunctor.mem_range.mpr ⟨x₀, ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  · rw [← h] at hx
    obtain ⟨x₀, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    refine SubgroupFunctor.mem_range.mpr ⟨x₀, ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
    group

/-- Two parabolics with a common Levi embedding whose ranges are conjugate are conjugate
by a point normalizing the Levi. -/
theorem exists_normalizing_conjugate (hG : IsConnectedReductive G)
    {P M P' : GroupScheme (Spec (CommRingCat.of k))}
    {p : P ⟶ G} {l : M ⟶ P} {p' : P' ⟶ G} {l' : M ⟶ P'}
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
    (hll : l' ≫ p' = l ≫ p) {g : rationalPoints G}
    (hg : SubgroupFunctor.range p' = SubgroupFunctor.range (p ≫ (G.innerIso g).hom)) :
    ∃ (n : rationalPoints G) (ψ : M ≅ M), ψ.hom ≫ l ≫ p = l ≫ p ≫ (G.innerIso n).hom ∧
      SubgroupFunctor.range p' = SubgroupFunctor.range (p ≫ (G.innerIso n).hom) := by
  have := hG.isAffineHom
  -- `P'` conjugated back by `g⁻¹` is represented by `P`.
  have hrange : SubgroupFunctor.range (p' ≫ (G.innerIso g⁻¹).hom) = SubgroupFunctor.range p := by
    rw [(SubgroupFunctor.range_comp_iso_eq_iff _ _ _).mpr hg, Category.assoc, ← innerIso_mul_hom,
      inv_mul_cancel, innerIso_one_hom, Category.comp_id]
  have hpc : IsClosedImmersion p.hom.hom.left := hp.isClosedSubgroup
  have hjc : IsClosedImmersion (p' ≫ (G.innerIso g⁻¹).hom).hom.hom.left :=
    (hp'.comp_iso (G.innerIso g⁻¹)).isClosedSubgroup
  have hP : (SubgroupFunctor.range p).IsRepresentedBy p := ⟨Over.mono_of_mono_left _, rfl⟩
  have hJ : (SubgroupFunctor.range p).IsRepresentedBy (p' ≫ (G.innerIso g⁻¹).hom) :=
    ⟨Over.mono_of_mono_left _, hrange⟩
  let θ : P' ≅ P := SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy hJ hP
  have hθ : θ.hom ≫ p = p' ≫ (G.innerIso g⁻¹).hom :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp hJ hP
  have hl'' : IsRationalLeviSubgroup (l' ≫ θ.hom) := hl'.comp_iso θ
  obtain ⟨U, r, hr, -⟩ := hl.exists_unipotentRadical
  obtain ⟨pt, ⟨ψ, hψ⟩, -⟩ := rationalLeviConjugacy k G hG P p hp M M l (l' ≫ θ.hom) hl hl'' U r hr
  set u : rationalPoints G := (pt ≫ r.hom.hom) ≫ p.hom.hom with hu
  have hpu : p ≫ (G.innerIso u).hom = (P.innerIso (pt ≫ r.hom.hom)).hom ≫ p :=
    comp_innerIso_hom_comp p (pt ≫ r.hom.hom)
  -- `u` conjugates `M` to the conjugate of `M` by `g⁻¹`.
  have hMu : l ≫ p ≫ (G.innerIso u).hom = ψ.hom ≫ l ≫ p ≫ (G.innerIso g⁻¹).hom := by
    rw [hpu, ← Category.assoc, hψ]
    simp only [Category.assoc]
    rw [hθ, ← Category.assoc l' p', hll, Category.assoc]
  refine ⟨g * u, ψ, ?_, ?_⟩
  · have h1 : l ≫ p ≫ (G.innerIso (g * u)).hom =
        (l ≫ p ≫ (G.innerIso u).hom) ≫ (G.innerIso g).hom := by
      rw [innerIso_mul_hom]
      simp only [Category.assoc]
    rw [h1, hMu]
    simp only [Category.assoc]
    rw [← innerIso_mul_hom, mul_inv_cancel, innerIso_one_hom, Category.comp_id]
  · rw [hg, innerIso_mul_hom, ← Category.assoc, hpu, Category.assoc, range_iso_comp]

/-- Comparing two conjugated ranges. -/
theorem range_comp_innerIso_mul_inv_eq {H H' : GroupScheme (Spec (CommRingCat.of k))}
    (q : H ⟶ G) (q' : H' ⟶ G) (a b : rationalPoints G)
    (h : SubgroupFunctor.range (q ≫ (G.innerIso a).hom) =
      SubgroupFunctor.range (q' ≫ (G.innerIso b).hom)) :
    SubgroupFunctor.range (q ≫ (G.innerIso (b⁻¹ * a)).hom) = SubgroupFunctor.range q' := by
  have h' := (SubgroupFunctor.range_comp_iso_eq_iff (q ≫ (G.innerIso a).hom)
    (q' ≫ (G.innerIso b).hom) (G.innerIso b⁻¹)).mpr h
  simp only [Category.assoc, ← innerIso_mul_hom] at h'
  rw [inv_mul_cancel, innerIso_one_hom, Category.comp_id] at h'
  exact h'

end Points

section Counting

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance twoParabolicPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

/-- The Jacquet module `r_R i_X ρ` along a parabolic `R` with the Levi embedding `l ≫ p`
has length the number `m` of double cosets of VI.5.3 (iii); their representatives `z i`
conjugate `R` to `P` or to `P'`, and distinct indices give distinct conjugates (parabolics
are self-normalizing). -/
theorem exists_doubleCoset_conjugates
    (hfilt : LeviJacquetInductionSupercuspidalFiltrationStatement.{u, v})
    (hG : IsConnectedReductive G) {P M P' : GroupScheme (Spec (CommRingCat.of k))}
    {p : P ⟶ G} {l : M ⟶ P} {p' : P' ⟶ G} (hl : IsRationalLeviSubgroup l)
    (hMC : ∀ (R : GroupScheme (Spec (CommRingCat.of k))) (pR : R ⟶ G) (lR : M ⟶ R),
      IsParabolicSubgroup pR → IsRationalLeviSubgroup lR → lR ≫ pR = l ≫ p →
        SubgroupFunctor.range pR = SubgroupFunctor.range p ∨
          SubgroupFunctor.range pR = SubgroupFunctor.range p')
    {QX UX : GroupScheme (Spec (CommRingCat.of k))}
    (qX : QX ⟶ G) (lX : M ⟶ QX) (rX : UX ⟶ QX)
    (hqX : IsParabolicSubgroup qX) (hlX : IsRationalLeviSubgroup lX)
    (hrX : LeviSubgroup.IsGeometricUnipotentRadical rX)
    (hmulX : IsIso (subgroupMultiplication lX rX)) (hX : lX ≫ qX = l ≫ p)
    {QR UR : GroupScheme (Spec (CommRingCat.of k))}
    (qR : QR ⟶ G) (lR : M ⟶ QR) (rR : UR ⟶ QR)
    (hqR : IsParabolicSubgroup qR) (hlR : IsRationalLeviSubgroup lR)
    (hrR : LeviSubgroup.IsGeometricUnipotentRadical rR)
    (hmulR : IsIso (subgroupMultiplication lR rR)) (hR : lR ≫ qR = l ≫ p) :
    haveI := hl.isConnectedReductive.isAffineHom
    letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
    haveI : LocallyCompactSpace (rationalPoints M) :=
      leviPoints_locallyCompactSpace qX lX hqX hlX
    haveI : NonarchimedeanGroup (rationalPoints M) :=
      leviPoints_nonarchimedeanGroup qX lX hqX hlX
    ∀ ρ : SmoothRep.{0, u, v} ℂ (rationalPoints M), ρ.IsIrreducible →
      (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
        (p₁ : P₁ ⟶ M) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
        (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
        (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
        (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
        ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj ρ)) →
      ∃ (m : ℕ) (z : Fin m → rationalPoints G),
        repLength ((leviJacquetFunctor.{u, max u v} qR lR rR hqR hrR hlR hmulR).obj
          ((leviInductionFunctor qX lX rX hqX hrX hlX hmulX).obj ρ)).representation = m ∧
        (∀ i, SubgroupFunctor.range (qR ≫ (G.innerIso (z i)).hom) =
            SubgroupFunctor.range p ∨
          SubgroupFunctor.range (qR ≫ (G.innerIso (z i)).hom) =
            SubgroupFunctor.range p') ∧
        (∀ i j, SubgroupFunctor.range (qR ≫ (G.innerIso (z i)).hom) =
            SubgroupFunctor.range (qR ≫ (G.innerIso (z j)).hom) → i = j) := by
  have := hl.isConnectedReductive.isAffineHom
  intro ρ hρ hρsc
  have hpre : ∃ (g : rationalPoints G) (φ : M ≅ M),
      φ.hom ≫ lR ≫ qR = lX ≫ qX ≫ (G.innerIso g).hom :=
    ⟨1, Iso.refl M, by
      rw [innerIso_one_hom, Category.comp_id, Iso.refl_hom, Category.id_comp, hR]
      exact hX.symm⟩
  obtain ⟨⟨m, c, z, φ, e, hz, hφ, -, s, hs⟩, -⟩ := hfilt k G hG QX M UX QR M UR
    qX lX rX hqX hlX hrX hmulX qR lR rR hqR hlR hrR hmulR hpre ρ hρsc
  refine ⟨m, z, ?_, ?_, ?_⟩
  · refine repLength_eq_of_hasSimpleFactors s (fun i => ?_)
    obtain ⟨E⟩ := hs i
    have hpull : (SmoothRep.pullback (e i) ρ).representation.IsIrreducible :=
      (isIrreducible_comp_continuousMulEquiv_iff ρ.representation (e i)).mpr hρ
    exact LengthTwo.isIrreducible_of_equiv E.symm hpull
  · intro i
    refine hMC _ (qR ≫ (G.innerIso (z i)).hom) ((φ i).inv ≫ lR)
      (hqR.comp_iso _) (hlR.iso_comp (φ i).symm) ?_
    rw [Category.assoc, ← hφ i, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, hX]
  · intro i j hij
    have hw := range_comp_innerIso_mul_inv_eq qR qR (z i) (z j) hij
    have hmem := mem_pointImage_of_range_comp_innerIso_eq hG hqR hw
    have hdc : DoubleCoset.mk (pointImage qX) (pointImage qR) (z j) =
        DoubleCoset.mk (pointImage qX) (pointImage qR) (z i) :=
      DoubleCoset.eq.mpr ⟨1, one_mem _, (z j)⁻¹ * z i, hmem, by group⟩
    rw [hz j, hz i] at hdc
    exact c.injective (Subtype.ext hdc.symm)

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [T2Space k] in
/-- Conjugates `P` or `P'` of one parabolic, with the injectivity of
`exists_doubleCoset_conjugates`, number at most two. -/
theorem card_le_two_of_conjugates {G : GroupScheme (Spec (CommRingCat.of k))}
    {QR P P' : GroupScheme (Spec (CommRingCat.of k))} {qR : QR ⟶ G} {p : P ⟶ G} {p' : P' ⟶ G}
    {m : ℕ} {z : Fin m → rationalPoints G}
    (hmem : ∀ i, SubgroupFunctor.range (qR ≫ (G.innerIso (z i)).hom) = SubgroupFunctor.range p ∨
      SubgroupFunctor.range (qR ≫ (G.innerIso (z i)).hom) = SubgroupFunctor.range p')
    (hinj : ∀ i j, SubgroupFunctor.range (qR ≫ (G.innerIso (z i)).hom) =
      SubgroupFunctor.range (qR ≫ (G.innerIso (z j)).hom) → i = j) : m ≤ 2 := by
  classical
  let f : Fin m → Bool := fun i =>
    decide (SubgroupFunctor.range (qR ≫ (G.innerIso (z i)).hom) = SubgroupFunctor.range p)
  have hf : Function.Injective f := by
    intro i j h
    simp only [f, decide_eq_decide] at h
    apply hinj
    by_cases hA : SubgroupFunctor.range (qR ≫ (G.innerIso (z i)).hom) = SubgroupFunctor.range p
    · rw [hA, h.mp hA]
    · have hB : ¬ SubgroupFunctor.range (qR ≫ (G.innerIso (z j)).hom) =
          SubgroupFunctor.range p := fun hB => hA (h.mpr hB)
      rw [(hmem i).resolve_left hA, (hmem j).resolve_left hB]
  simpa using Fintype.card_le_of_injective f hf

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [T2Space k] in
/-- Two families of conjugates of two non-conjugate parabolics, each injective, number at
most two in total. -/
theorem card_add_le_two_of_conjugates {G : GroupScheme (Spec (CommRingCat.of k))}
    {Q₁ Q₂ P P' : GroupScheme (Spec (CommRingCat.of k))} {q₁ : Q₁ ⟶ G} {q₂ : Q₂ ⟶ G}
    {p : P ⟶ G} {p' : P' ⟶ G} {m₁ m₂ : ℕ}
    {z₁ : Fin m₁ → rationalPoints G} {z₂ : Fin m₂ → rationalPoints G}
    (hmem₁ : ∀ i, SubgroupFunctor.range (q₁ ≫ (G.innerIso (z₁ i)).hom) =
      SubgroupFunctor.range p ∨
      SubgroupFunctor.range (q₁ ≫ (G.innerIso (z₁ i)).hom) = SubgroupFunctor.range p')
    (hmem₂ : ∀ i, SubgroupFunctor.range (q₂ ≫ (G.innerIso (z₂ i)).hom) =
      SubgroupFunctor.range p ∨
      SubgroupFunctor.range (q₂ ≫ (G.innerIso (z₂ i)).hom) = SubgroupFunctor.range p')
    (hinj₁ : ∀ i j, SubgroupFunctor.range (q₁ ≫ (G.innerIso (z₁ i)).hom) =
      SubgroupFunctor.range (q₁ ≫ (G.innerIso (z₁ j)).hom) → i = j)
    (hinj₂ : ∀ i j, SubgroupFunctor.range (q₂ ≫ (G.innerIso (z₂ i)).hom) =
      SubgroupFunctor.range (q₂ ≫ (G.innerIso (z₂ j)).hom) → i = j)
    (hnc : ∀ (i : Fin m₁) (j : Fin m₂), SubgroupFunctor.range (q₁ ≫ (G.innerIso (z₁ i)).hom) ≠
      SubgroupFunctor.range (q₂ ≫ (G.innerIso (z₂ j)).hom)) : m₁ + m₂ ≤ 2 := by
  classical
  let R : Fin m₁ ⊕ Fin m₂ → SubgroupFunctor G := fun x => Sum.elim
    (fun i => SubgroupFunctor.range (q₁ ≫ (G.innerIso (z₁ i)).hom))
    (fun j => SubgroupFunctor.range (q₂ ≫ (G.innerIso (z₂ j)).hom)) x
  have hmem : ∀ x, R x = SubgroupFunctor.range p ∨ R x = SubgroupFunctor.range p' := by
    rintro (i | j)
    exacts [hmem₁ i, hmem₂ j]
  let f : Fin m₁ ⊕ Fin m₂ → Bool := fun x => decide (R x = SubgroupFunctor.range p)
  have hR : Function.Injective R := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hinj₁ i j h)
    · exact absurd h (hnc i j)
    · exact absurd h.symm (hnc j i)
    · exact congrArg Sum.inr (hinj₂ i j h)
  have hf : Function.Injective f := by
    intro x y h
    simp only [f, decide_eq_decide] at h
    apply hR
    by_cases hA : R x = SubgroupFunctor.range p
    · rw [hA, h.mp hA]
    · have hB : ¬ R y = SubgroupFunctor.range p := fun hB => hA (h.mpr hB)
      rw [(hmem x).resolve_left hA, (hmem y).resolve_left hB]
  simpa using Fintype.card_le_of_injective f hf

end Counting

section Helpers

/-- Schur's lemma: a nonzero intertwiner between irreducible representations is
bijective. -/
theorem bijective_of_isIrreducible_of_ne_zero {K : Type*} [Field K] {Γ : Type*} [Monoid Γ]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ρ : Representation K Γ V} {σ : Representation K Γ W}
    (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible) (f : ρ.IntertwiningMap σ) (hf : f ≠ 0) :
    Function.Bijective f := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule] at hρ hσ
  have hF : Representation.IntertwiningMap.equivLinearMapAsModule ρ σ f ≠ 0 :=
    fun h => hf ((LinearEquiv.map_eq_zero_iff _).mp h)
  have hb := LinearMap.bijective_of_ne_zero hF
  exact hb

/-- A nonzero intertwiner has a nonzero source. -/
theorem nontrivial_of_intertwiningMap_ne_zero {K : Type*} [Field K] {Γ : Type*} [Monoid Γ]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ρ : Representation K Γ V} {σ : Representation K Γ W}
    (f : ρ.IntertwiningMap σ) (hf : f ≠ 0) : Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  apply hf
  apply Representation.IntertwiningMap.ext
  ext v
  rw [Subsingleton.elim v 0]
  simp

end Helpers

section TwoParabolics

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance twoParabolicMainPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

/-- Frobenius reciprocity turns a nonzero map into an induced representation into a
nonzero map out of the Jacquet module. -/
theorem exists_leviJacquet_ne_zero_of_ne_zero (hG : IsConnectedReductive G)
    {Q M U : GroupScheme (Spec (CommRingCat.of k))}
    (q : Q ⟶ G) (lQ : M ⟶ Q) (rQ : U ⟶ Q)
    (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ)
    (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
    (hmulQ : IsIso (subgroupMultiplication lQ rQ)) :
    haveI := hlQ.isConnectedReductive.isAffineHom
    letI : TopologicalSpace (rationalPoints M) := leviPointTopology lQ hlQ
    haveI : LocallyCompactSpace (rationalPoints M) :=
      leviPoints_locallyCompactSpace q lQ hq hlQ
    haveI : NonarchimedeanGroup (rationalPoints M) :=
      leviPoints_nonarchimedeanGroup q lQ hq hlQ
    ∀ (σ : SmoothRep.{0, u, v} ℂ (rationalPoints M))
      (Y : SmoothRep.{0, u, w} ℂ (rationalPoints G))
      (F : Y.representation.IntertwiningMap ((leviInductionFunctor q lQ rQ hq hrQ hlQ hmulQ).obj σ).representation),
      F ≠ 0 → ∃ t : ((leviJacquetFunctor q lQ rQ hq hrQ hlQ hmulQ).obj
        Y).representation.IntertwiningMap σ.representation, t ≠ 0 := by
  have := hlQ.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology lQ hlQ
  have := leviPoints_locallyCompactSpace q lQ hq hlQ
  have := leviPoints_nonarchimedeanGroup q lQ hq hlQ
  intro σ Y F hF
  obtain ⟨e, -⟩ := leviFrobeniusReciprocity.{u, v, w} k G hG Q M U q lQ rQ hq hlQ hrQ hmulQ Y σ
  exact ⟨e F, fun h => hF ((LinearEquiv.map_eq_zero_iff e).mp h)⟩

end TwoParabolics

section Statement

/-- A nonzero value on an invariant subspace makes its inclusion and the restricted
intertwiner nonzero. -/
theorem subtype_ne_zero_of_exists {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {B C : SmoothRep.{0, u, w} ℂ Γ} (F : B.representation.IntertwiningMap C.representation)
    (S : Subrepresentation B.representation) (h : ∃ v ∈ S, F v ≠ 0) :
    SmoothRep.hom (SmoothRep.subtype B S) ≠ 0 ∧
      F.comp (SmoothRep.hom (SmoothRep.subtype B S)) ≠ 0 := by
  obtain ⟨v, hvS, hFv⟩ := h
  have hv : v ≠ 0 := fun h => hFv (by rw [h, map_zero])
  refine ⟨fun h => hv ?_, fun h => hFv ?_⟩
  · exact congrArg (fun φ => φ (⟨v, hvS⟩ : S.toSubmodule)) h
  · exact congrArg (fun φ => φ (⟨v, hvS⟩ : S.toSubmodule)) h

/-- Composing a nonzero intertwiner with an injective one gives a nonzero intertwiner. -/
theorem comp_ne_zero_of_injective {K : Type*} [Field K] {Γ : Type*} [Monoid Γ]
    {V W X : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup X] [Module K X]
    {ρ : Representation K Γ V} {σ : Representation K Γ W} {τ : Representation K Γ X}
    (g : σ.IntertwiningMap τ) (hg : Function.Injective g) (F : ρ.IntertwiningMap σ)
    (hF : F ≠ 0) : g.comp F ≠ 0 := by
  intro hgF
  apply hF
  apply Representation.IntertwiningMap.ext
  ext y
  apply hg
  have := congrArg (fun φ => φ y) hgF
  simpa using this

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance twoParabolicStatementPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

/-- Exactness of the represented normalized Jacquet functor. -/
theorem leviJacquet_mapsShortExactIntertwiners (hG : IsConnectedReductive G)
    {Q M U : GroupScheme (Spec (CommRingCat.of k))}
    (q : Q ⟶ G) (lQ : M ⟶ Q) (rQ : U ⟶ Q)
    (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ)
    (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
    (hmulQ : IsIso (subgroupMultiplication lQ rQ)) :
    haveI := hlQ.isConnectedReductive.isAffineHom
    letI : TopologicalSpace (rationalPoints M) := leviPointTopology lQ hlQ
    Derivative.Mirabolic.MapsShortExactIntertwiners
      (leviJacquetFunctor.{u, w} q lQ rQ hq hrQ hlQ hmulQ) := by
  intro A B C a b ha hb hab
  have hx := (leviParabolicFunctorsExact.{u, w}
    k G hG Q M U q lQ rQ hq hlQ hrQ hmulQ).2 a b ⟨ha, hb, hab⟩
  exact ⟨hx.1, hx.2.2, hx.2.1⟩

/-- A nonzero map into an induced representation gives a Jacquet module of positive
length. -/
theorem one_le_repLength_leviJacquet_of_ne_zero (hG : IsConnectedReductive G)
    {Q M U : GroupScheme (Spec (CommRingCat.of k))}
    (q : Q ⟶ G) (lQ : M ⟶ Q) (rQ : U ⟶ Q)
    (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ)
    (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
    (hmulQ : IsIso (subgroupMultiplication lQ rQ)) :
    haveI := hlQ.isConnectedReductive.isAffineHom
    letI : TopologicalSpace (rationalPoints M) := leviPointTopology lQ hlQ
    haveI : LocallyCompactSpace (rationalPoints M) :=
      leviPoints_locallyCompactSpace q lQ hq hlQ
    haveI : NonarchimedeanGroup (rationalPoints M) :=
      leviPoints_nonarchimedeanGroup q lQ hq hlQ
    ∀ (σ : SmoothRep.{0, u, v} ℂ (rationalPoints M))
      (Y : SmoothRep.{0, u, w} ℂ (rationalPoints G))
      (F : Y.representation.IntertwiningMap ((leviInductionFunctor q lQ rQ hq hrQ hlQ hmulQ).obj σ).representation), F ≠ 0 →
      1 ≤ repLength ((leviJacquetFunctor q lQ rQ hq hrQ hlQ hmulQ).obj
        Y).representation := by
  intro σ Y F hF
  obtain ⟨t, ht⟩ := exists_leviJacquet_ne_zero_of_ne_zero hG q lQ rQ hq hlQ hrQ hmulQ σ Y F hF
  have := nontrivial_of_intertwiningMap_ne_zero t ht
  exact Order.one_le_iff_pos.mpr (repLength_pos_iff.mpr this)

/-- If a Jacquet module `r_X Y` is irreducible and `Y` maps nontrivially into `i_X ρ` and
into `i_X σ`, with `ρ` and `σ` irreducible, then `ρ` and `σ` are equivalent. -/
theorem nonempty_equiv_of_repLength_leviJacquet_eq_one (hG : IsConnectedReductive G)
    {Q M U : GroupScheme (Spec (CommRingCat.of k))}
    (q : Q ⟶ G) (lQ : M ⟶ Q) (rQ : U ⟶ Q)
    (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ)
    (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
    (hmulQ : IsIso (subgroupMultiplication lQ rQ)) :
    haveI := hlQ.isConnectedReductive.isAffineHom
    letI : TopologicalSpace (rationalPoints M) := leviPointTopology lQ hlQ
    haveI : LocallyCompactSpace (rationalPoints M) :=
      leviPoints_locallyCompactSpace q lQ hq hlQ
    haveI : NonarchimedeanGroup (rationalPoints M) :=
      leviPoints_nonarchimedeanGroup q lQ hq hlQ
    ∀ (ρ σ : SmoothRep.{0, u, v} ℂ (rationalPoints M)), ρ.IsIrreducible → σ.IsIrreducible →
      ∀ (Y : SmoothRep.{0, u, w} ℂ (rationalPoints G)),
        repLength ((leviJacquetFunctor q lQ rQ hq hrQ hlQ hmulQ).obj
          Y).representation = 1 →
        ∀ (F1 : Y.representation.IntertwiningMap ((leviInductionFunctor q lQ rQ hq hrQ hlQ hmulQ).obj ρ).representation)
          (F2 : Y.representation.IntertwiningMap ((leviInductionFunctor q lQ rQ hq hrQ hlQ hmulQ).obj σ).representation),
          F1 ≠ 0 → F2 ≠ 0 → Nonempty (ρ.representation.Equiv σ.representation) := by
  intro ρ σ hρ hσ Y hY F1 F2 h1 h2
  obtain ⟨t1, ht1⟩ := exists_leviJacquet_ne_zero_of_ne_zero hG q lQ rQ hq hlQ hrQ hmulQ ρ Y F1 h1
  obtain ⟨t2, ht2⟩ := exists_leviJacquet_ne_zero_of_ne_zero hG q lQ rQ hq hlQ hrQ hmulQ σ Y F2 h2
  have hirr := repLength_eq_one_iff.mp hY
  let e1 := t1.ofBijective (bijective_of_isIrreducible_of_ne_zero hirr hρ t1 ht1)
  let e2 := t2.ofBijective (bijective_of_isIrreducible_of_ne_zero hirr hσ t2 ht2)
  exact ⟨e1.symm.trans e2⟩

/-- Detection along `P` or `P'` of the irreducible subquotients of an induction from a
parabolic with the common Levi embedding. -/
theorem nontrivial_leviJacquet_of_twoParabolic
    (hns : LeviJacquetInductionNoSupercuspidalStatement.{u, v}) (hG : IsConnectedReductive G)
    {P M N P' N' : GroupScheme (Spec (CommRingCat.of k))}
    (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
    (hmul : IsIso (subgroupMultiplication l r))
    (p' : P' ⟶ G) (l' : M ⟶ P') (r' : N' ⟶ P')
    (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
    (hr' : LeviSubgroup.IsGeometricUnipotentRadical r')
    (hmul' : IsIso (subgroupMultiplication l' r'))
    (hMC : ∀ (R : GroupScheme (Spec (CommRingCat.of k))) (pR : R ⟶ G) (lR : M ⟶ R),
      IsParabolicSubgroup pR → IsRationalLeviSubgroup lR → lR ≫ pR = l ≫ p →
        SubgroupFunctor.range pR = SubgroupFunctor.range p ∨
          SubgroupFunctor.range pR = SubgroupFunctor.range p')
    {QX UX : GroupScheme (Spec (CommRingCat.of k))}
    (qX : QX ⟶ G) (lX : M ⟶ QX) (rX : UX ⟶ QX)
    (hqX : IsParabolicSubgroup qX) (hlX : IsRationalLeviSubgroup lX)
    (hrX : LeviSubgroup.IsGeometricUnipotentRadical rX)
    (hmulX : IsIso (subgroupMultiplication lX rX)) (hX : lX ≫ qX = l ≫ p) :
    haveI := hl.isConnectedReductive.isAffineHom
    letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
    haveI : LocallyCompactSpace (rationalPoints M) :=
      leviPoints_locallyCompactSpace qX lX hqX hlX
    haveI : NonarchimedeanGroup (rationalPoints M) :=
      leviPoints_nonarchimedeanGroup qX lX hqX hlX
    ∀ ρ : SmoothRep.{0, u, v} ℂ (rationalPoints M),
      (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
        (p₁ : P₁ ⟶ M) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
        (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
        (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
        (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
        ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj ρ)) →
      ∀ B : SmoothRep.{0, u, max u v} ℂ (rationalPoints G), B.IsIrreducible →
        SmoothRep.IsSubquotient B ((leviInductionFunctor qX lX rX hqX hrX hlX hmulX).obj ρ) →
        Nontrivial ((leviJacquetFunctor p l r hp hr hl hmul).obj B) ∨
          Nontrivial ((leviJacquetFunctor p' l' r' hp' hr' hl' hmul').obj B) := by
  have := hl.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace qX lX hqX hlX
  have := leviPoints_nonarchimedeanGroup qX lX hqX hlX
  intro ρ hρsc B hB hsub
  obtain ⟨Q, U, q, lQ, rQ, hq, hlQ, hrQ, hmulQ, hlev, hJ⟩ :=
    exists_leviEmbedding_nontrivial_jacquet hns hG qX lX rX hqX hlX hrX hmulX ρ
      hρsc B hB hsub
  rcases hMC Q q lQ hq hlQ (hlev.trans hX) with h | h
  · left
    exact nontrivial_leviJacquet_of_range_eq_comp_innerIso q lQ rQ hq hlQ hrQ hmulQ
      p l r hp hl hr hmul 1 (by rw [innerIso_one_hom, Category.comp_id]; exact h.symm) B hJ
  · right
    exact nontrivial_leviJacquet_of_range_eq_comp_innerIso q lQ rQ hq hlQ hrQ hmulQ
      p' l' r' hp' hl' hr' hmul' 1 (by rw [innerIso_one_hom, Category.comp_id]; exact h.symm)
      B hJ

end Statement


section Cases

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance twoParabolicCasesPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

/-- The two-parabolic case when `P'` is not conjugate to `P`: the Jacquet functors along
`P` and `P'` together detect every irreducible subquotient, the total length is at most
two, and a subrepresentation of total length one cannot carry a nonzero map to both
inductions (Frobenius reciprocity). -/
theorem haveSameJordanHolderFactors_twoParabolic_of_not_conj
    (hfilt : LeviJacquetInductionSupercuspidalFiltrationStatement.{u, v})
    (hns : LeviJacquetInductionNoSupercuspidalStatement.{u, v}) (hG : IsConnectedReductive G)
    {P M N P' N' : GroupScheme (Spec (CommRingCat.of k))}
    (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
    (hmul : IsIso (subgroupMultiplication l r))
    (p' : P' ⟶ G) (l' : M ⟶ P') (r' : N' ⟶ P')
    (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
    (hr' : LeviSubgroup.IsGeometricUnipotentRadical r')
    (hmul' : IsIso (subgroupMultiplication l' r')) (hll : l' ≫ p' = l ≫ p)
    (hMC : ∀ (R : GroupScheme (Spec (CommRingCat.of k))) (pR : R ⟶ G) (lR : M ⟶ R),
      IsParabolicSubgroup pR → IsRationalLeviSubgroup lR → lR ≫ pR = l ≫ p →
        SubgroupFunctor.range pR = SubgroupFunctor.range p ∨
          SubgroupFunctor.range pR = SubgroupFunctor.range p')
    (hconj : ¬ ∃ g : rationalPoints G,
      SubgroupFunctor.range p' = SubgroupFunctor.range (p ≫ (G.innerIso g).hom)) :
    haveI := hl.isConnectedReductive.isAffineHom
    letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
    haveI : LocallyCompactSpace (rationalPoints M) := leviPoints_locallyCompactSpace p l hp hl
    haveI : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup p l hp hl
    ∀ ρ : SmoothRep.{0, u, v} ℂ (rationalPoints M), ρ.IsIrreducible →
      (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
        (p₁ : P₁ ⟶ M) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
        (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
        (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
        (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
        ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj ρ)) →
      ∀ (f : (leviInductionFunctor p l r hp hr hl hmul).obj ρ ⟶
          (leviInductionFunctor p' l' r' hp' hr' hl' hmul').obj ρ)
        (f' : (leviInductionFunctor p' l' r' hp' hr' hl' hmul').obj ρ ⟶
          (leviInductionFunctor p l r hp hr hl hmul).obj ρ),
        SmoothRep.hom f ≠ 0 → SmoothRep.hom f' ≠ 0 →
        HaveSameJordanHolderFactors
          (SmoothRep.toRep.obj ((leviInductionFunctor p l r hp hr hl hmul).obj ρ))
          (SmoothRep.toRep.obj ((leviInductionFunctor p' l' r' hp' hr' hl' hmul').obj ρ)) := by
  classical
  intro ρ hρ hρsc f f' hA hA'
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  -- Counting for an induction from `P` or `P'` along both Jacquet functors.
  have hcount : ∀ {QX UX : GroupScheme (Spec (CommRingCat.of k))}
      (qX : QX ⟶ G) (lX : M ⟶ QX) (rX : UX ⟶ QX)
      (hqX : IsParabolicSubgroup qX) (hlX : IsRationalLeviSubgroup lX)
      (hrX : LeviSubgroup.IsGeometricUnipotentRadical rX)
      (hmulX : IsIso (subgroupMultiplication lX rX)), lX ≫ qX = l ≫ p →
      repLength ((leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).obj
          ((leviInductionFunctor qX lX rX hqX hrX hlX hmulX).obj ρ)).representation +
        repLength ((leviJacquetFunctor.{u, max u v} p' l' r' hp' hr' hl' hmul').obj
          ((leviInductionFunctor qX lX rX hqX hrX hlX hmulX).obj ρ)).representation ≤ 2 := by
    intro QX UX qX lX rX hqX hlX hrX hmulX hX
    obtain ⟨m₁, z₁, hlen₁, hmem₁, hinj₁⟩ := exists_doubleCoset_conjugates hfilt hG hl hMC
      qX lX rX hqX hlX hrX hmulX hX p l r hp hl hr hmul rfl ρ hρ hρsc
    obtain ⟨m₂, z₂, hlen₂, hmem₂, hinj₂⟩ := exists_doubleCoset_conjugates hfilt hG hl hMC
      qX lX rX hqX hlX hrX hmulX hX p' l' r' hp' hl' hr' hmul' hll ρ hρ hρsc
    have hnc : ∀ (i : Fin m₁) (j : Fin m₂),
        SubgroupFunctor.range (p ≫ (G.innerIso (z₁ i)).hom) ≠
          SubgroupFunctor.range (p' ≫ (G.innerIso (z₂ j)).hom) := by
      intro i j h
      exact hconj ⟨(z₂ j)⁻¹ * z₁ i, (range_comp_innerIso_mul_inv_eq p p' _ _ h).symm⟩
    rw [hlen₁, hlen₂]
    exact_mod_cast card_add_le_two_of_conjugates hmem₁ hmem₂ hinj₁ hinj₂ hnc
  have key : ∀ Y : SmoothRep.{0, u, max u v} ℂ (rationalPoints G),
      repLength ((leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).obj Y).representation +
        repLength ((leviJacquetFunctor.{u, max u v} p' l' r' hp' hr' hl' hmul').obj
          Y).representation = 1 →
      ∀ (F1 : Y.representation.IntertwiningMap
          ((leviInductionFunctor p l r hp hr hl hmul).obj ρ).representation)
        (F2 : Y.representation.IntertwiningMap
          ((leviInductionFunctor p' l' r' hp' hr' hl' hmul').obj ρ).representation),
        F1 ≠ 0 → F2 ≠ 0 → False := by
    intro Y hY F1 F2 h1 h2
    have hsum := add_le_add (one_le_repLength_leviJacquet_of_ne_zero hG p l r hp hl hr hmul ρ Y
      F1 h1) (one_le_repLength_leviJacquet_of_ne_zero hG p' l' r' hp' hl' hr' hmul' ρ Y F2 h2)
    rw [hY] at hsum
    norm_num at hsum
  have hfam : ∀ Y : SmoothRep.{0, u, max u v} ℂ (rationalPoints G),
      familyLength (fun b : Bool => cond b (leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul)
        (leviJacquetFunctor.{u, max u v} p' l' r' hp' hr' hl' hmul')) Y =
      repLength ((leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).obj Y).representation +
        repLength ((leviJacquetFunctor.{u, max u v} p' l' r' hp' hr' hl' hmul').obj
          Y).representation := by
    intro Y
    unfold familyLength
    rw [Fintype.sum_bool]
    rfl
  refine haveSameJordanHolderFactors_of_familyLength_le_two
    (J := fun b : Bool => cond b (leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul)
      (leviJacquetFunctor.{u, max u v} p' l' r' hp' hr' hl' hmul'))
    (fun b => by
      cases b
      · exact leviJacquet_mapsShortExactIntertwiners hG p' l' r' hp' hl' hr' hmul'
      · exact leviJacquet_mapsShortExactIntertwiners hG p l r hp hl hr hmul) _ _ ?_ ?_
    (by rw [hfam]; exact hcount p l r hp hl hr hmul rfl)
    (by rw [hfam]; exact hcount p' l' r' hp' hl' hr' hmul' hll)
    (SmoothRep.hom f) (SmoothRep.hom f') hA hA' ?_ ?_
  · intro B hB hsub
    rcases nontrivial_leviJacquet_of_twoParabolic hns hG p l r hp hl hr hmul p' l' r' hp' hl' hr'
        hmul' hMC p l r hp hl hr hmul rfl ρ hρsc B hB hsub with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · intro B hB hsub
    rcases nontrivial_leviJacquet_of_twoParabolic hns hG p l r hp hl hr hmul p' l' r' hp' hl' hr'
        hmul' hMC p' l' r' hp' hl' hr' hmul' hll ρ hρsc B hB hsub with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · intro S hS hAS
    obtain ⟨hι, hAι⟩ := subtype_ne_zero_of_exists (SmoothRep.hom f) S hAS
    exact (key _ ((hfam _).symm.trans hS) _ _ hι hAι).elim
  · intro S hS hAS
    obtain ⟨hι, hAι⟩ := subtype_ne_zero_of_exists (SmoothRep.hom f') S hAS
    exact (key _ ((hfam _).symm.trans hS) _ _ hAι hι).elim

/-- The two-parabolic case when `P'` is conjugate to `P`, by a point `n` normalizing `M`:
the Jacquet functor along `P` alone detects, and `i_{P'} ρ ≅ i_P (ρ ∘ ψ)` where `ψ` is the
automorphism of `M` induced by `n`. -/
theorem haveSameJordanHolderFactors_twoParabolic_of_conj
    (hfilt : LeviJacquetInductionSupercuspidalFiltrationStatement.{u, v})
    (hns : LeviJacquetInductionNoSupercuspidalStatement.{u, v}) (hG : IsConnectedReductive G)
    {P M N P' N' : GroupScheme (Spec (CommRingCat.of k))}
    (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
    (hmul : IsIso (subgroupMultiplication l r))
    (p' : P' ⟶ G) (l' : M ⟶ P') (r' : N' ⟶ P')
    (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
    (hr' : LeviSubgroup.IsGeometricUnipotentRadical r')
    (hmul' : IsIso (subgroupMultiplication l' r')) (hll : l' ≫ p' = l ≫ p)
    (hMC : ∀ (R : GroupScheme (Spec (CommRingCat.of k))) (pR : R ⟶ G) (lR : M ⟶ R),
      IsParabolicSubgroup pR → IsRationalLeviSubgroup lR → lR ≫ pR = l ≫ p →
        SubgroupFunctor.range pR = SubgroupFunctor.range p ∨
          SubgroupFunctor.range pR = SubgroupFunctor.range p')
    (n : rationalPoints G) (ψ : M ≅ M) (hψ : ψ.hom ≫ l ≫ p = l ≫ p ≫ (G.innerIso n).hom)
    (hn : SubgroupFunctor.range p' = SubgroupFunctor.range (p ≫ (G.innerIso n).hom)) :
    haveI := hl.isConnectedReductive.isAffineHom
    letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
    haveI : LocallyCompactSpace (rationalPoints M) := leviPoints_locallyCompactSpace p l hp hl
    haveI : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup p l hp hl
    ∀ ρ : SmoothRep.{0, u, v} ℂ (rationalPoints M), ρ.IsIrreducible →
      (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
        (p₁ : P₁ ⟶ M) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
        (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
        (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
        (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
        ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj ρ)) →
      ∀ (f : (leviInductionFunctor p l r hp hr hl hmul).obj ρ ⟶
          (leviInductionFunctor p' l' r' hp' hr' hl' hmul').obj ρ)
        (f' : (leviInductionFunctor p' l' r' hp' hr' hl' hmul').obj ρ ⟶
          (leviInductionFunctor p l r hp hr hl hmul).obj ρ),
        SmoothRep.hom f ≠ 0 → SmoothRep.hom f' ≠ 0 →
        HaveSameJordanHolderFactors
          (SmoothRep.toRep.obj ((leviInductionFunctor p l r hp hr hl hmul).obj ρ))
          (SmoothRep.toRep.obj ((leviInductionFunctor p' l' r' hp' hr' hl' hmul').obj ρ)) := by
  classical
  intro ρ hρ hρsc f f' hA hA'
  have := hl.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have hlevi : l' ≫ p' = ψ.symm.hom ≫ l ≫ p ≫ (G.innerIso n).hom := by
    rw [hll, Iso.symm_hom, ← hψ]
    simp
  have hm : ∀ m : rationalPoints M,
      ambientIsoPointsEquiv ψ (ambientIsoPointsEquiv ψ.symm m) = m := fun m =>
    (ambientIsoPointsEquiv ψ).apply_symm_apply m
  obtain ⟨σ0, hσ0, ⟨Φ⟩⟩ : ∃ σ0 : SmoothRep.{0, u, v} ℂ (rationalPoints M), σ0.IsIrreducible ∧
      Nonempty ((leviInductionFunctor p' l' r' hp' hr' hl' hmul').obj ρ ≅
        (leviInductionFunctor p l r hp hr hl hmul).obj σ0) :=
    ⟨SmoothRep.pullback (ambientIsoPointsEquiv ψ) ρ,
      (isIrreducible_comp_continuousMulEquiv_iff ρ.representation _).mpr hρ,
      ⟨(leviInductionIsoOfConj p l r hp hl hr hmul p' l' r' hp' hl' hr' hmul' n ψ.symm hn hlevi
        (SmoothRep.pullback (ambientIsoPointsEquiv ψ) ρ) ≪≫
        (leviInductionFunctor p' l' r' hp' hr' hl' hmul').mapIso
          (SmoothRep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℂ ρ) (fun m => by
            ext v
            change ρ.representation (ambientIsoPointsEquiv ψ (ambientIsoPointsEquiv ψ.symm m)) v =
              ρ.representation m v
            rw [hm])))).symm⟩⟩
  have key : ∀ Y : SmoothRep.{0, u, max u v} ℂ (rationalPoints G),
      repLength ((leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).obj Y).representation = 1 →
      ∀ (F1 : Y.representation.IntertwiningMap
          ((leviInductionFunctor p l r hp hr hl hmul).obj ρ).representation)
        (F2 : Y.representation.IntertwiningMap
          ((leviInductionFunctor p l r hp hr hl hmul).obj σ0).representation),
        F1 ≠ 0 → F2 ≠ 0 →
        Nonempty (((leviInductionFunctor p l r hp hr hl hmul).obj ρ).representation.Equiv
          ((leviInductionFunctor p' l' r' hp' hr' hl' hmul').obj ρ).representation) := by
    intro Y hY F1 F2 h1 h2
    obtain ⟨E⟩ := nonempty_equiv_of_repLength_leviJacquet_eq_one hG p l r hp hl hr hmul ρ σ0 hρ
      hσ0 Y hY F1 F2 h1 h2
    exact ⟨SmoothRep.equivOfIso ((leviInductionFunctor p l r hp hr hl hmul).mapIso
      (SmoothRep.mkIso E) ≪≫ Φ.symm)⟩
  have htransfer : ∀ B : SmoothRep.{0, u, max u v} ℂ (rationalPoints G),
      Nontrivial ((leviJacquetFunctor p' l' r' hp' hr' hl' hmul').obj B) →
        Nontrivial ((leviJacquetFunctor p l r hp hr hl hmul).obj B) := fun B h =>
    nontrivial_leviJacquet_of_range_eq_comp_innerIso p' l' r' hp' hl' hr' hmul'
      p l r hp hl hr hmul (n⁻¹ * 1) (range_comp_innerIso_mul_inv_eq p' p 1 n (by
        rw [innerIso_one_hom, Category.comp_id]; exact hn)).symm B h
  have hcount : ∀ {QX UX : GroupScheme (Spec (CommRingCat.of k))}
      (qX : QX ⟶ G) (lX : M ⟶ QX) (rX : UX ⟶ QX)
      (hqX : IsParabolicSubgroup qX) (hlX : IsRationalLeviSubgroup lX)
      (hrX : LeviSubgroup.IsGeometricUnipotentRadical rX)
      (hmulX : IsIso (subgroupMultiplication lX rX)), lX ≫ qX = l ≫ p →
      repLength ((leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).obj
          ((leviInductionFunctor qX lX rX hqX hrX hlX hmulX).obj ρ)).representation ≤ 2 := by
    intro QX UX qX lX rX hqX hlX hrX hmulX hX
    obtain ⟨m, z, hlen, hmem, hinj⟩ := exists_doubleCoset_conjugates hfilt hG hl hMC
      qX lX rX hqX hlX hrX hmulX hX p l r hp hl hr hmul rfl ρ hρ hρsc
    rw [hlen]
    exact_mod_cast card_le_two_of_conjugates hmem hinj
  have hfam : ∀ Y : SmoothRep.{0, u, max u v} ℂ (rationalPoints G),
      familyLength (fun _ : PUnit.{1} => leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul) Y =
        repLength ((leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).obj Y).representation := by
    intro Y
    unfold familyLength
    rw [Fintype.sum_unique]
  refine haveSameJordanHolderFactors_of_familyLength_le_two
    (J := fun _ : PUnit.{1} => leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul)
    (fun _ => leviJacquet_mapsShortExactIntertwiners hG p l r hp hl hr hmul) _ _ ?_ ?_
    (by rw [hfam]; exact hcount p l r hp hl hr hmul rfl)
    (by rw [hfam]; exact hcount p' l' r' hp' hl' hr' hmul' hll)
    (SmoothRep.hom f) (SmoothRep.hom f') hA hA' ?_ ?_
  · intro B hB hsub
    refine ⟨PUnit.unit, ?_⟩
    rcases nontrivial_leviJacquet_of_twoParabolic hns hG p l r hp hl hr hmul p' l' r' hp' hl' hr'
        hmul' hMC p l r hp hl hr hmul rfl ρ hρsc B hB hsub with h | h
    · exact h
    · exact htransfer B h
  · intro B hB hsub
    refine ⟨PUnit.unit, ?_⟩
    rcases nontrivial_leviJacquet_of_twoParabolic hns hG p l r hp hl hr hmul p' l' r' hp' hl' hr'
        hmul' hMC p' l' r' hp' hl' hr' hmul' hll ρ hρsc B hB hsub with h | h
    · exact h
    · exact htransfer B h
  · intro S hS hAS
    obtain ⟨hι, hAι⟩ := subtype_ne_zero_of_exists (SmoothRep.hom f) S hAS
    exact key _ ((hfam _).symm.trans hS) _ _ hι
      (comp_ne_zero_of_injective _ (SmoothRep.hom_hom_injective Φ) _ hAι)
  · intro S hS hAS
    obtain ⟨hι, hAι⟩ := subtype_ne_zero_of_exists (SmoothRep.hom f') S hAS
    exact key _ ((hfam _).symm.trans hS) _ _ hAι
      (comp_ne_zero_of_injective _ (SmoothRep.hom_hom_injective Φ) _ hι)


end Cases

section Main

/-- Internal statement (maximal-Levi step of Renard VI.5.4 (i) ⇒ (iii)): let `P = MN` and
`P' = MN'` be actual parabolics with the same Levi embedding `l' ≫ p' = l ≫ p`, such that
every actual parabolic with a rational Levi `M → R` and the same Levi embedding has the
range of `P` or of `P'`. For an irreducible representation `ρ` of `M(k)` whose normalized
Jacquet modules vanish along every proper actual parabolic of `M`, the inductions
`i_P ρ` and `i_{P'} ρ` have the same Jordan–Hölder factors with multiplicities. -/
def LeviSupercuspidalTwoParabolicFactorsStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [T2Space k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (P M N P' N' : GroupScheme (Spec (CommRingCat.of k)))
      (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
      (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
      (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
      (hmul : IsIso (subgroupMultiplication l r))
      (p' : P' ⟶ G) (l' : M ⟶ P') (r' : N' ⟶ P')
      (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
      (hr' : LeviSubgroup.IsGeometricUnipotentRadical r')
      (hmul' : IsIso (subgroupMultiplication l' r')),
      l' ≫ p' = l ≫ p →
      (∀ (R : GroupScheme (Spec (CommRingCat.of k))) (pR : R ⟶ G) (lR : M ⟶ R),
        IsParabolicSubgroup pR → IsRationalLeviSubgroup lR → lR ≫ pR = l ≫ p →
          SubgroupFunctor.range pR = SubgroupFunctor.range p ∨
            SubgroupFunctor.range pR = SubgroupFunctor.range p') →
      haveI := hl.isConnectedReductive.isAffineHom
      letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
      haveI : LocallyCompactSpace (rationalPoints M) := leviPoints_locallyCompactSpace p l hp hl
      haveI : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup p l hp hl
      ∀ ρ : SmoothRep.{0, u, v} ℂ (rationalPoints M),
        ρ.IsIrreducible →
        (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
          (p₁ : P₁ ⟶ M) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
          (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
          (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
          (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
          ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj ρ)) →
        HaveSameJordanHolderFactors
          (SmoothRep.toRep.obj ((leviInductionFunctor p l r hp hr hl hmul).obj ρ))
          (SmoothRep.toRep.obj ((leviInductionFunctor p' l' r' hp' hr' hl' hmul').obj ρ))

/-- The maximal-Levi step of Renard VI.5.4 (i) ⇒ (iii) from VI.5.3 (iii), VI.5.3 (ii) and
the implication (i) ⇒ (ii). -/
theorem leviSupercuspidalTwoParabolicFactors_of_inputs
    (hfilt : LeviJacquetInductionSupercuspidalFiltrationStatement.{u, v})
    (hns : LeviJacquetInductionNoSupercuspidalStatement.{u, v})
    (hhom : LeviSupercuspidalAssociationHomStatement.{u, v}) :
    LeviSupercuspidalTwoParabolicFactorsStatement.{u, v} := by
  intro k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P M N P' N' p l r hp hl hr hmul p' l' r' hp' hl' hr' hmul' hll hMC ρ hρ hρsc
  have := hl.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have hT : ∀ (m : rationalPoints M) (x : ρ),
      (LinearEquiv.refl ℂ ρ) (ρ.representation m x) =
        ρ.representation (rationalPoints.map (Iso.refl M).hom m) ((LinearEquiv.refl ℂ ρ) x) := by
    intro m x
    simp only [LinearEquiv.refl_apply]
    rfl
  obtain ⟨f, x, hx⟩ := hhom k G hG P M N P' M N' p l r hp hl hr hmul p' l' r' hp' hl' hr' hmul'
    ρ ρ hρ hρsc hρ hρsc ⟨1, Iso.refl M, by
      rw [innerIso_one_hom, Category.comp_id, Iso.refl_hom, Category.id_comp, hll],
      LinearEquiv.refl ℂ ρ, hT⟩
  obtain ⟨f', x', hx'⟩ := hhom k G hG P' M N' P M N p' l' r' hp' hl' hr' hmul' p l r hp hl hr hmul
    ρ ρ hρ hρsc hρ hρsc ⟨1, Iso.refl M, by
      rw [innerIso_one_hom, Category.comp_id, Iso.refl_hom, Category.id_comp, hll],
      LinearEquiv.refl ℂ ρ, hT⟩
  have hA : SmoothRep.hom f ≠ 0 := fun h => hx (by rw [h]; rfl)
  have hA' : SmoothRep.hom f' ≠ 0 := fun h => hx' (by rw [h]; rfl)
  by_cases hconj : ∃ g : rationalPoints G,
      SubgroupFunctor.range p' = SubgroupFunctor.range (p ≫ (G.innerIso g).hom)
  · obtain ⟨g, hg⟩ := hconj
    obtain ⟨n, ψ, hψ, hn⟩ := exists_normalizing_conjugate hG hp hl hp' hl' hll hg
    exact haveSameJordanHolderFactors_twoParabolic_of_conj hfilt hns hG p l r hp hl hr hmul
      p' l' r' hp' hl' hr' hmul' hll hMC n ψ hψ hn ρ hρ hρsc f f' hA hA'
  · exact haveSameJordanHolderFactors_twoParabolic_of_not_conj hfilt hns hG p l r hp hl hr hmul
      p' l' r' hp' hl' hr' hmul' hll hMC hconj ρ hρ hρsc f f' hA hA'

end Main


end Langlands.Aubert.General.RepresentedParabolic
