import Langlands.GroupScheme.FppfQuotientComparison
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.PseudoParabolicAmbientTransport
import Langlands.GroupScheme.Rational.SplitComponentProof

/-! # Actions on characteristic subgroups and quotients -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {Θ : Type u} [Group Θ]

private def actionOfHomFamily {X : Type v} [Category X] {A : X}
    (f : Θ → (A ⟶ A)) (h₁ : f 1 = 𝟙 A) (hmul : ∀ s t, f (s * t) = f t ≫ f s) :
    Θ →* Aut A where
  toFun t := Aut.of
    { hom := f t
      inv := f t⁻¹
      hom_inv_id := by rw [← hmul, inv_mul_cancel, h₁]
      inv_hom_id := by rw [← hmul, mul_inv_cancel, h₁] }
  map_one' := Aut.ext (Iso.ext h₁)
  map_mul' s t := Aut.ext (Iso.ext (hmul s t))

section Scheme

variable {B : Scheme.{u}} {E Q U : GroupScheme B}

/-- An action on a quotient compatible with the specified source action. -/
structure QuotientAutAction (q : E ⟶ Q) (θ : Θ →* Aut E) where
  action : Θ →* Aut Q
  comp_eq (t : Θ) : q ≫ (action t).asIso.hom = (θ t).asIso.hom ≫ q

/-- A quasi-compact fppf quotient carries any action preserving its full kernel on all tests. -/
theorem nonempty_quotientAutAction (q : E ⟶ Q) [QuasiCompact q.hom.hom.left]
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (kernelι q)) q)
    (θ : Θ →* Aut E) (hk : ∀ t, kernelι q ≫ (θ t).asIso.hom ≫ q = 0) :
    Nonempty (QuotientAutAction q θ) := by
  let : Flat q.hom.hom.left := hq.1
  let : Surjective q.hom.hom.left := hq.2.1
  let f (t : Θ) := FpqcHomDescent.hom q ((θ t).asIso.hom ≫ q) (hk t)
  have hf (t : Θ) : q ≫ f t = (θ t).asIso.hom ≫ q :=
    FpqcHomDescent.fac q _ (hk t)
  have h₁ : f 1 = 𝟙 Q := by
    apply FppfQuotientComparison.hom_ext hq
    rw [hf, map_one, Aut.one_asIso, Iso.refl_hom, Category.id_comp, Category.comp_id]
  have hmul (s t : Θ) : f (s * t) = f t ≫ f s := by
    apply FppfQuotientComparison.hom_ext hq
    rw [hf, map_mul, Aut.mul_asIso, Iso.trans_hom, Category.assoc, ← Category.assoc q,
      hf, Category.assoc, hf]
  exact ⟨⟨actionOfHomFamily f h₁ hmul, hf⟩⟩

/-- A stable represented closed subgroup carries the restriction of the original action. -/
theorem IsClosedSubgroup.exists_restrictedAction {i : U ⟶ E} (hi : IsClosedSubgroup i)
    (θ : Θ →* Aut E)
    (hstable : ∀ t, SubgroupFunctor.range (i ≫ (θ t).asIso.hom) ≤ SubgroupFunctor.range i) :
    ∃ θU : Θ →* Aut U, ∀ t, (θU t).asIso.hom ≫ i = i ≫ (θ t).asIso.hom := by
  let : IsClosedImmersion i.hom.hom.left := hi
  let hir : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨Over.mono_of_mono_left _, rfl⟩
  let f (t : Θ) := hir.factorHom (i ≫ (θ t).asIso.hom) (hstable t)
  have hf (t : Θ) : f t ≫ i = i ≫ (θ t).asIso.hom :=
    hir.factorHom_comp (i ≫ (θ t).asIso.hom) (hstable t)
  have h₁ : f 1 = 𝟙 U := by
    apply hir.hom_ext
    rw [hf, map_one, Aut.one_asIso, Iso.refl_hom, Category.id_comp, Category.comp_id]
  have hmul (s t : Θ) : f (s * t) = f t ≫ f s := by
    apply hir.hom_ext
    rw [hf, map_mul, Aut.mul_asIso, Iso.trans_hom, Category.assoc, hf s,
      ← Category.assoc (f t), hf t, Category.assoc]
  exact ⟨actionOfHomFamily f h₁ hmul, hf⟩

end Scheme

section Field

variable {k : Type u} [Field k]
    {E Q U : GroupScheme (Spec (CommRingCat.of k))}

/-- The represented unipotent radical is preserved by every automorphism. -/
theorem IsUnipotentRadical.range_comp_aut_le {i : U ⟶ E} (hi : IsUnipotentRadical i)
    (e : E ≅ E) : SubgroupFunctor.range (i ≫ e.hom) ≤ SubgroupFunctor.range i := by
  have he := hi.comp_iso e
  exact hi.greatest U _ he.isClosedSubgroup he.smooth he.connectedSpace he.isUnipotent he.isNormal

/-- An action on a group descends to an actual quasi-compact fppf quotient
with the unipotent radical as its full kernel. -/
theorem IsUnipotentRadical.nonempty_quotientAutAction {i : U ⟶ E}
    (hi : IsUnipotentRadical i) (q : E ⟶ Q) [QuasiCompact q.hom.hom.left]
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q) (θ : Θ →* Aut E) :
    Nonempty (QuotientAutAction q θ) := by
  have hquot : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (kernelι q)) q := by
    rw [hq.2.2.2]
    exact hq
  apply Langlands.GroupScheme.nonempty_quotientAutAction q hquot θ
  intro t
  have hrange : SubgroupFunctor.range (kernelι q ≫ (θ t).asIso.hom) ≤
      SubgroupFunctor.range (kernelι q) := by
    rw [hq.2.2.2]
    exact (SubgroupFunctor.range_comp_mono hq.2.2.2.le _).trans
      (hi.range_comp_aut_le (θ t).asIso)
  rw [← Category.assoc]
  apply Grp.hom_ext
  change (kernelι q ≫ (θ t).asIso.hom).hom.hom ≫ q.hom.hom = 1
  apply (mem_range_kernelι_iff q _).mp
  exact hrange _ (SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩)

/-- The largest central split torus carries the action induced by every
prescribed group of automorphisms of its ambient affine field group. -/
theorem exists_equivariant_largestCentralSplitTorus [IsAffineHom E.X.hom]
    [LocallyOfFiniteType E.X.hom] (θ : Θ →* Aut E) :
    ∃ (Z : CommGroupScheme (Spec (CommRingCat.of k))) (i : Z.toGrp ⟶ E),
      IsCentralSplitTorus i ∧
      (∀ (T : CommGroupScheme (Spec (CommRingCat.of k))) (j : T.toGrp ⟶ E),
        IsSplitTorus T.toGrp → IsCentral j → ∃ f : T.toGrp ⟶ Z.toGrp, f ≫ i = j) ∧
      ∃ θZ : Θ →* Aut Z.toGrp, ∀ t, (θZ t).asIso.hom ≫ i = i ≫ (θ t).asIso.hom := by
  let : IsAffine E.X.left := isAffine_of_isAffineHom E.X.hom
  obtain ⟨Z, i, hi, hmax⟩ :=
    exists_largestCentralSplitTorus E (finiteType_coordinateAlgebra E)
  refine ⟨Z, i, hi, hmax, hi.1.2.exists_restrictedAction θ ?_⟩
  intro t
  obtain ⟨f, hf⟩ := hmax Z (i ≫ (θ t).asIso.hom) hi.1.1 (hi.2.comp_iso (θ t).asIso)
  exact SubgroupFunctor.range_le_of_factor f hf

end Field

end Langlands.GroupScheme
