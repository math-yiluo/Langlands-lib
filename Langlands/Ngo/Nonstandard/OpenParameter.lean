import Langlands.Ngo.Nonstandard.ComparisonSlice
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! # A comparison slice inside a nonempty open of affine space -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

namespace Langlands.Ngo.Nonstandard

/-- A nonempty open of affine space with a map to the arithmetic comparison base.
The map need only be defined on the open. -/
structure OpenParameter (k : Type u) [Field k] where
  Z : Over (Spec (.of k))
  [lft : LocallyOfFiniteType Z.hom]
  [qc : QuasiCompact Z.hom]
  [sep : IsSeparated Z.hom]
  ι : Type u
  [finite : Finite ι]
  U : (Spec (.of (MvPolynomial ι k))).Opens
  nonempty : ∃ x : PrimeSpectrum (MvPolynomial ι k), x ∈ U
  i : Over.mk (U.ι ≫ Spec.algebraMap k (MvPolynomial ι k)) ⟶ Z

namespace OpenParameter
attribute [local instance] lft qc sep finite
variable {k : Type u} [Field k]

/-- Basic opens commute with extension of scalars, and a nonzero polynomial
remains nonzero after extension to the algebraic closure. -/
theorem geometricDomain {ι : Type u} {f : MvPolynomial ι k} (hf : f ≠ 0) :
    IsDomain (AlgebraicClosure k ⊗[k] Localization.Away f) := by
  let K := AlgebraicClosure k
  have : IsDomain (K ⊗[k] MvPolynomial ι k) :=
    (MvPolynomial.algebraTensorAlgEquiv (σ := ι) k K).toRingEquiv.isDomain_iff.mpr inferInstance
  have nz : (1 : K) ⊗ₜ[k] f ≠ 0 := by
    intro h
    apply hf
    apply Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
    rw [map_zero]
    exact h
  exact (IsLocalization.Away.tensorProductEquivTMulRight k K f (Localization.Away f)).toRingEquiv.isDomain_iff.mpr
    (Localization.Away.isDomain nz)

variable (P : OpenParameter k)

/-- Select a nonempty principal open mapping into the allowed locus. -/
theorem exists_basic : ∃ f : MvPolynomial P.ι k, f ≠ 0 ∧
    Set.range (Spec.algebraMap (MvPolynomial P.ι k) (Localization.Away f)).base ⊆ P.U := by
  obtain ⟨x, hx⟩ := P.nonempty
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hx', sub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx P.U.isOpen
  refine ⟨f, ?_, ?_⟩
  · intro hf
    subst f
    exact hx' (Ideal.zero_mem _)
  · erw [PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
    exact sub

/-- Equation of the chosen principal open. -/
def equation : MvPolynomial P.ι k := P.exists_basic.choose

abbrev R := Localization.Away P.equation

/-- Factor the principal localization through the given open. -/
def inclusion : Spec (.of P.R) ⟶ P.U.toScheme :=
  IsOpenImmersion.lift P.U.ι (Spec.algebraMap (MvPolynomial P.ι k) P.R)
    (P.U.range_ι.symm ▸ P.exists_basic.choose_spec.2)

@[reassoc]
theorem inclusion_ι : P.inclusion ≫ P.U.ι = Spec.algebraMap (MvPolynomial P.ι k) P.R :=
  IsOpenImmersion.lift_fac _ _ _

theorem inclusion_over : P.inclusion ≫ P.U.ι ≫ Spec.algebraMap k (MvPolynomial P.ι k) =
    Spec.algebraMap k P.R := by
  rw [inclusion_ι_assoc, Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
  congr 1

/-- A slice over the original comparison base. -/
def slice : ComparisonSlice k where
  Z := P.Z
  A := P.R
  ft := by
    have : Algebra.FiniteType (MvPolynomial P.ι k) P.R :=
      IsLocalization.finiteType_of_monoid_fg (Submonoid.powers P.equation) _
    exact Algebra.FiniteType.trans (S := MvPolynomial P.ι k) inferInstance inferInstance
  integral := geometricDomain P.exists_basic.choose_spec.1
  i := Over.homMk (P.inclusion ≫ P.i.left) (by
    rw [Category.assoc, Over.w]
    exact P.inclusion_over)

attribute [local instance] ComparisonSlice.ring ComparisonSlice.algebra

variable {E : Type u} [Field E] [Algebra k E]

/-- A parameter of the slice gives a point on the original open over the same field. -/
def parameter (p : P.slice.A →ₐ[k] E) :
    (P.U.ι ≫ Spec.algebraMap k (MvPolynomial P.ι k)).fieldPoints E := by
  refine ⟨Spec.map (CommRingCat.ofHom p.toRingHom) ≫ P.inclusion, ?_⟩
  rw [Category.assoc, inclusion_over, Spec.algebraMap, ← Spec.map_comp]
  congr 1
  ext a
  exact p.commutes a

theorem sectionAt_parameter (p : P.slice.A →ₐ[k] E) :
    (P.slice.sectionAt p).1 ≫ pullback.fst P.Z.hom (Spec.algebraMap k E) =
      (P.parameter p).1 ≫ P.i.left := by
  exact (P.slice.sectionAt_fst p).trans (Category.assoc _ _ _).symm

/-- The rational parameters on the full open, before choosing a principal open. -/
abbrev Parameters (L : Type u) [Field L] [Algebra k L] :=
  (P.U.ι ≫ Spec.algebraMap k (MvPolynomial P.ι k)).fieldPoints L

/-- The image on the extended base of an arbitrary parameter on the open. -/
def sectionAt (y : P.Parameters E) : (P.slice.extend E).hom.fieldPoints E := by
  have eq : (y.1 ≫ P.i.left) ≫ P.Z.hom = 𝟙 _ ≫ Spec.algebraMap k E := by
    rw [Category.id_comp, Category.assoc, Over.w]
    exact y.2
  refine ⟨pullback.lift _ _ eq, ?_⟩
  change pullback.lift _ _ eq ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom (algebraMap E E))
  rw [pullback.lift_snd, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

def point [Finite E] (y : P.Parameters E) : (P.slice.extend E).left.finitePoints :=
  ⟨_, (P.slice.extend E).hom.base_mem_finitePoints_of_fieldPoints E (P.sectionAt y)
    (IsLocalRing.closedPoint _)⟩

theorem point_parameter [Finite E] (p : P.slice.A →ₐ[k] E) :
    P.point (P.parameter p) = P.slice.point p := by
  have eq : (P.sectionAt (P.parameter p)).1 = (P.slice.sectionAt p).1 := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst ..).trans (P.sectionAt_parameter p).symm
    · exact (P.sectionAt (P.parameter p)).2.trans (P.slice.sectionAt p).2.symm
  exact Subtype.ext (congrArg (fun f : Spec (.of E) ⟶ (P.slice.extend E).left =>
    f.base (IsLocalRing.closedPoint _)) eq)

theorem points_large [Finite k] :
    ∃ n₀ : ℕ, ∀ (L : Type u) [Field L] [Algebra k L] [Finite L],
      n₀ ≤ Module.finrank k L → Nonempty (P.Parameters L) := by
  obtain ⟨n₀, h⟩ := P.slice.points_large
  exact ⟨n₀, fun L _ _ _ hl => (h L hl).map P.parameter⟩

end OpenParameter
end Langlands.Ngo.Nonstandard
