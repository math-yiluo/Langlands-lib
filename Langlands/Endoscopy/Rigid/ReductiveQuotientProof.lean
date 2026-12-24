import Langlands.Endoscopy.Rigid.ReductiveQuotientStatement
import Langlands.Endoscopy.Rigid.TorusKernelDivision
import Langlands.Endoscopy.Rigid.GerbeCocycles
import Langlands.GroupScheme.FiniteTypeMonomorphismProof
import Langlands.GroupScheme.HomImage
import Langlands.GroupScheme.CentralIsogeny.FiniteKernelQuotient
import Langlands.GroupScheme.SplitExistence.ExtPoints
import Langlands.GroupScheme.AffineCartierSmoothProof

/-! # The quotient `Ḡ = G/Z` of an object of `𝓡` in characteristic zero: proof

For `X : ReductiveObject F` with `X.IsValid K`, `F` of characteristic zero and `K` a
separable (hence algebraic) closure of `F`, the given morphism `q : G → Ḡ` is an fppf quotient
of `G` by the subgroup functor of `Z` and a central isogeny. -/

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] {X : ReductiveObject F}

namespace ReductiveObject.IsValid

section AlgClosed

variable [IsAlgClosed K] [CharZero F]

/-- The composite `Z → G → Ḡ` is trivial: two morphisms out of the reduced finite group `Z`
agree once they agree on `K`-points, and on `K`-points this is the kernel condition. -/
theorem z_comp_q (hX : X.IsValid K) : X.z.hom.hom ≫ X.q.hom.hom = 1 := by
  have := hX.finite
  have := hX.reductive_bar.isAffineHom
  apply hom_ext_of_affinePoints K
  intro x
  rw [MonObj.comp_one, ← Category.assoc]
  have hmem : x ≫ X.z.hom.hom ∈ pointSubgroup K X.z := ⟨x, affinePointsTarget_apply _ _ _ _⟩
  have h1 := (hX.ker _).mpr hmem
  rw [affinePointsTarget_apply] at h1
  exact h1

omit [IsAlgClosed K] [CharZero F] in
/-- `z : Z → G` is a closed subgroup: a monomorphism of separated group schemes of finite type
over a field is a closed immersion. -/
theorem isClosedSubgroup_z (hX : X.IsValid K) : IsClosedSubgroup X.z := by
  have := hX.finite
  have := hX.mono
  have := hX.reductive.isAffineHom
  have := hX.reductive.smooth
  exact finiteTypeMonomorphism F X.Z X.G X.z

omit [IsAlgClosed K] in
/-- The scheme-theoretic kernel of `q` is reduced (Cartier). -/
theorem isReduced_kernel (hX : X.IsValid K) : IsReduced (GroupScheme.kernel X.q).X.left := by
  have := hX.reductive.isAffineHom
  have := hX.reductive.smooth
  have := hX.reductive_bar.isAffineHom
  have : IsClosedImmersion (kernelι X.q).hom.hom.left := kernelι_isClosedImmersion X.q
  have : IsAffineHom (GroupScheme.kernel X.q).X.hom := by
    rw [← Over.w (kernelι X.q).hom.hom]
    infer_instance
  have : LocallyOfFiniteType (GroupScheme.kernel X.q).X.hom := by
    rw [← Over.w (kernelι X.q).hom.hom]
    infer_instance
  exact AffineCartierSmoothProof.isReduced (GroupScheme.kernel X.q)

/-- Every point of the scheme-theoretic kernel of `q` comes from `Z`. -/
theorem range_kernelι_le (hX : X.IsValid K) :
    SubgroupFunctor.range (kernelι X.q) ≤ SubgroupFunctor.range X.z := by
  have := hX.isReduced_kernel
  have := hX.reductive.isAffineHom
  have := hX.reductive.smooth
  have := hX.reductive_bar.isAffineHom
  have : IsClosedImmersion (kernelι X.q).hom.hom.left := kernelι_isClosedImmersion X.q
  have : LocallyOfFiniteType (GroupScheme.kernel X.q).X.hom := by
    rw [← Over.w (kernelι X.q).hom.hom]
    infer_instance
  refine SplitExistence.range_le_of_extPoints K hX.isClosedSubgroup_z fun x => ?_
  have hx : (x ≫ (kernelι X.q).hom.hom) ≫ X.q.hom.hom = 1 :=
    (mem_range_kernelι_iff X.q _).mp (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)
  obtain ⟨y, hy⟩ := (hX.ker (x ≫ (kernelι X.q).hom.hom)).mp
    (by rw [affinePointsTarget_apply]; exact hx)
  rw [affinePointsTarget_apply] at hy
  exact ⟨y, hy⟩

/-- Every point of `Z` lies in the scheme-theoretic kernel of `q`. -/
theorem range_z_le (hX : X.IsValid K) :
    SubgroupFunctor.range X.z ≤ SubgroupFunctor.range (kernelι X.q) := by
  intro T x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  rw [mem_range_kernelι_iff, Category.assoc, hX.z_comp_q, MonObj.comp_one]

/-- `q` is flat, surjective, quasi-compact and locally of finite presentation: it factors as a
faithfully flat morphism onto its schematic image followed by the inclusion of the image, and
the inclusion is an isomorphism because every `K`-point of the reduced scheme `Ḡ` lifts. -/
theorem flat_surjective_quasiCompact_lfp (hX : X.IsValid K) :
    Flat X.q.hom.hom.left ∧ Surjective X.q.hom.hom.left ∧ QuasiCompact X.q.hom.hom.left ∧
      LocallyOfFinitePresentation X.q.hom.hom.left := by
  have := hX.reductive.smooth
  have := hX.reductive.isAffineHom
  have := hX.reductive.connectedSpace
  have := hX.reductive_bar.smooth
  have := hX.reductive_bar.isAffineHom
  obtain ⟨D, inc, fac, hinc, hfac, hflat, hsurj, hqc, hlfp, -, -, -⟩ := HomImage.exists_image X.q
  have : IsClosedImmersion inc.hom.hom.left := hinc
  have : IsReduced X.Gbar.X.left := AffineCartierSmoothProof.isReduced X.Gbar
  obtain ⟨a, ha⟩ := SplitExistence.exists_factor_of_extPoints K (𝟙 X.Gbar.X) inc.hom.hom
    fun x => by
      obtain ⟨g, hg⟩ := hX.surjective x
      rw [affinePointsTarget_apply] at hg
      let g' : SplitExistence.extPoint K ⟶ X.G.X := g
      refine ⟨g' ≫ fac.hom.hom, ?_⟩
      change g' ≫ (fac ≫ inc).hom.hom = x ≫ 𝟙 _
      rw [hfac, Category.comp_id]
      exact hg
  have hsplit : a.left ≫ inc.hom.hom.left = 𝟙 _ := by
    rw [← Over.comp_left, ha]
    rfl
  have : IsSplitEpi inc.hom.hom.left := ⟨⟨⟨a.left, hsplit⟩⟩⟩
  have : IsIso inc.hom.hom.left := isIso_of_mono_of_isSplitEpi _
  have hq : X.q.hom.hom.left = fac.hom.hom.left ≫ inc.hom.hom.left := by
    rw [← hfac]
    rfl
  rw [hq]
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The range of the inclusion of the scheme-theoretic kernel of `q` is the range of `z`. -/
theorem range_kernelι_eq_of_isAlgClosed (hX : X.IsValid K) :
    SubgroupFunctor.range (kernelι X.q) = SubgroupFunctor.range X.z :=
  le_antisymm hX.range_kernelι_le hX.range_z_le

theorem isFppfQuotient_of_isAlgClosed (hX : X.IsValid K) :
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range X.z) X.q := by
  obtain ⟨h1, h2, -, h4⟩ := hX.flat_surjective_quasiCompact_lfp
  exact ⟨h1, h2, h4, hX.range_kernelι_eq_of_isAlgClosed⟩

theorem isCentralIsogeny_of_isAlgClosed (hX : X.IsValid K) : IsCentralIsogeny X.q := by
  have := hX.finite
  have : QuasiCompact X.q.hom.hom.left := hX.flat_surjective_quasiCompact_lfp.2.2.1
  exact hX.isFppfQuotient_of_isAlgClosed.isCentralIsogeny_of_finite_subgroup hX.mono hX.central

end AlgClosed

section SepClosure

variable [CharZero F] [IsSepClosure F K]

/-- Characteristic zero: the range of the inclusion of the scheme-theoretic kernel of `q` is
the range of `z`, as subgroup functors of `G`. -/
theorem range_kernelι_eq (hX : X.IsValid K) :
    SubgroupFunctor.range (kernelι X.q) = SubgroupFunctor.range X.z := by
  have := IsAlgClosure.isAlgClosed (R := F) (K := K)
  exact hX.range_kernelι_eq_of_isAlgClosed

/-- Characteristic zero: `q` is an fppf quotient of `G` by the subgroup functor of `Z`. -/
theorem isFppfQuotient (hX : X.IsValid K) :
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range X.z) X.q := by
  have := IsAlgClosure.isAlgClosed (R := F) (K := K)
  exact hX.isFppfQuotient_of_isAlgClosed

/-- Characteristic zero: `q` is a central isogeny. -/
theorem isCentralIsogeny (hX : X.IsValid K) : IsCentralIsogeny X.q := by
  have := IsAlgClosure.isAlgClosed (R := F) (K := K)
  exact hX.isCentralIsogeny_of_isAlgClosed

end SepClosure

section Local

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

variable [IsSepClosure F K] {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}

/-- Over a field with a local invariant (a local field of characteristic zero): the range of
the kernel inclusion of `q` is the range of `z`. -/
theorem range_kernelι_eq_of_isLocalInvariant (hinv : IsLocalInvariant F K inv)
    (hX : X.IsValid K) :
    SubgroupFunctor.range (kernelι X.q) = SubgroupFunctor.range X.z := by
  have := hinv.charZero_base
  exact hX.range_kernelι_eq

/-- Over a field with a local invariant: `q` is an fppf quotient of `G` by `Z`. -/
theorem isFppfQuotient_of_isLocalInvariant (hinv : IsLocalInvariant F K inv)
    (hX : X.IsValid K) :
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range X.z) X.q := by
  have := hinv.charZero_base
  exact hX.isFppfQuotient

/-- Over a field with a local invariant: `q` is a central isogeny. -/
theorem isCentralIsogeny_of_isLocalInvariant (hinv : IsLocalInvariant F K inv)
    (hX : X.IsValid K) : IsCentralIsogeny X.q := by
  have := hinv.charZero_base
  exact hX.isCentralIsogeny

end Local

end ReductiveObject.IsValid

/-- The statement `ReductiveQuotientStatement`. -/
theorem reductiveQuotient : ReductiveQuotientStatement.{u} := by
  intro F K _ _ _ _ _ X hX
  exact ⟨hX.isFppfQuotient, hX.isCentralIsogeny⟩

end Langlands.Endoscopy.Rigid
