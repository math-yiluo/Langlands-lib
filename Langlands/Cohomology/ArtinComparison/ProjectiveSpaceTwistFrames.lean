import Langlands.Cohomology.ArtinComparison.AnalyticFrameCoordinates
import Langlands.Cohomology.ArtinComparison.AnalyticFrameTransport
import StacksFrontier.AlgebraicGeometry.ProjTrivialization.Basic
import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistTensorPow
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceCharts

/-! # Local frames and monomial sections of the twists of relative projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace SheafOfModules

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LocalFrame

section SchemePullback

variable {X Y : Scheme.{0}} (f : X ⟶ Y) {M : Y.Modules} {U V : Y.Opens} {ι : Type}
  [Fintype ι]

/-- The frame of the inverse image of a module on the inverse image of an open, obtained from
a frame on the open. -/
def pullbackFrame (b : free ι ≅ M.over U) :
    free ι ≅ ((Scheme.Modules.pullback f).obj M).over (f ⁻¹ᵁ U) :=
  pullbackFreeOverIso f.toRingCatSheafHom U b (Iso.refl _)

/-- The basis sections of the transported frame are the images of the basis sections under the
unit of the inverse-image adjunction. -/
theorem unit_frameBasis_pullback (b : free ι ≅ M.over U) (h : V ≤ U) (j : ι) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op V)
        (frameBasis b h j) =
      frameBasis (pullbackFrame f b) (f.preimage_mono h) j := by
  unfold frameBasis
  erw [freeSectionsBasis_apply b (op (Over.mk (homOfLE h))) j,
    freeSectionsBasis_apply (pullbackFrame f b)
      (op (Over.mk (homOfLE (f.preimage_mono h)))) j]
  have ht := (pullbackFreeOverIso_ι_apply f.toRingCatSheafHom b (Iso.refl _)
    (homOfLE h) j).symm
  rw [Iso.refl_hom, Adjunction.homEquiv_id] at ht
  exact ht

/-- Coordinates in a transported frame are the inverse images of the coordinates. -/
theorem unit_frameBasis_pullback_repr (b : free ι ≅ M.over U) (h : V ≤ U)
    (x : M.val.obj (op V)) (j : ι) :
    (frameBasis (pullbackFrame f b) (f.preimage_mono h)).repr
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op V) x) j =
      f.app V ((frameBasis b h).repr x j) := by
  let unitAt := ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op V)
  let l : M.val.obj (op V) →ₛₗ[(f.app V).hom]
      ((Scheme.Modules.pullback f).obj M).val.obj (op (f ⁻¹ᵁ V)) :=
    { toFun := unitAt
      map_add' := map_add unitAt.hom
      map_smul' := unitAt.hom.map_smul }
  exact basis_repr_semilinear (frameBasis b h) (frameBasis (pullbackFrame f b) (f.preimage_mono h))
    l (unit_frameBasis_pullback f b h) x j

end SchemePullback

end LocalFrame

namespace TwistFrames

open AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

variable (n D : ℕ)

/-- The grading of `ℤ[X₀, …, Xₙ]` by total degree, in universe zero. -/
abbrev 𝒜 : ℕ → Submodule (ULift.{0} ℤ) (MvPolynomial (Fin (n + 1)) (ULift.{0} ℤ)) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{0} ℤ)

/-- The twist index `D · 1`, the degree of the twist trivialized by `X i ^ D` on `D₊(X i)`. -/
abbrev twistIndex : ℤ := (D : ℤ) * ((1 : ℕ) : ℤ)

/-- The degree-`D` twisting sheaf of the integral model of projective space. -/
abbrev integralTwist : (projectiveSpaceAtUniverse.{0} n).Modules :=
  twistingSheaf (𝒜 n) (twistIndex D)

theorem X_mem_one (i : Fin (n + 1)) :
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) (ULift.{0} ℤ)) ∈ 𝒜 n 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X _ _)

/-- The standard open `D₊(X i)` of the integral model. -/
abbrev chartOpen (i : Fin (n + 1)) : (projectiveSpaceAtUniverse.{0} n).Opens :=
  Proj.basicOpen (𝒜 n) (MvPolynomial.X i)

/-- The section `X i ^ D` of the twist over `D₊(X i)`. -/
def chartSection (i : Fin (n + 1)) : (integralTwist n D).val.obj (op (chartOpen n i)) :=
  Stacks.AlgebraicGeometry.ProjTrivialization.trivializingSection (𝒜 n) (X_mem_one n i) (D : ℤ)
    le_rfl

theorem chartSection_bijective (i : Fin (n + 1)) (W : (projectiveSpaceAtUniverse.{0} n).Opens)
    (hW : W ≤ chartOpen n i) :
    Function.Bijective fun c : Unit → (projectiveSpaceAtUniverse.{0} n).ringCatSheaf.obj.obj (op W) ↦
      ∑ j, c j • (integralTwist n D).val.map (homOfLE hW).op (chartSection n D i) := by
  have h := Stacks.AlgebraicGeometry.ProjTrivialization.bijective_trivializingHom (𝒜 n)
    (X_mem_one n i) (D : ℤ) hW
  have he : (fun c : Unit → (projectiveSpaceAtUniverse.{0} n).ringCatSheaf.obj.obj (op W) ↦
      ∑ j, c j • (integralTwist n D).val.map (homOfLE hW).op (chartSection n D i)) =
      (Stacks.AlgebraicGeometry.ProjTrivialization.trivializingHom (𝒜 n) (X_mem_one n i) (D : ℤ)
        hW) ∘ (Equiv.funUnique Unit _) := by
    funext c
    simp only [Finset.univ_unique, Finset.sum_singleton, Function.comp_apply]
    rfl
  rw [he]
  exact h.comp (Equiv.funUnique Unit _).bijective

/-- The frame of the twist on `D₊(X i)` given by `X i ^ D`. -/
def chartFrame (i : Fin (n + 1)) : free Unit ≅ (integralTwist n D).over (chartOpen n i) :=
  LocalFrame.ofSections (fun _ ↦ chartSection n D i) (chartSection_bijective n D i)

theorem frameBasis_chartFrame (i : Fin (n + 1)) {W : (projectiveSpaceAtUniverse.{0} n).Opens}
    (hW : W ≤ chartOpen n i) (u : Unit) :
    LocalFrame.frameBasis (chartFrame n D i) hW u =
      (integralTwist n D).val.map (homOfLE hW).op (chartSection n D i) :=
  LocalFrame.frameBasis_ofSections _ _ hW u

/-- Exponent vectors `α` of the monomials `X^α` of total degree `D` in `X₀, …, Xₙ`. -/
abbrev Exponent : Type := ↥(Finset.Nat.antidiagonalTuple (n + 1) D)

/-- The monomial `X^α = ∏ⱼ Xⱼ ^ αⱼ`. -/
def monomial (α : Fin (n + 1) → ℕ) : MvPolynomial (Fin (n + 1)) (ULift.{0} ℤ) :=
  ∏ j, MvPolynomial.X j ^ α j

theorem monomial_mem (α : Exponent n D) : monomial n α.1 ∈ 𝒜 n D := by
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun j ↦ MvPolynomial.X j ^ α.1 j) α.1
    (fun j _ ↦ MvPolynomial.isHomogeneous_X_pow (R := ULift.{0} ℤ) j (α.1 j))
  rw [(Finset.Nat.mem_antidiagonalTuple).1 α.2] at h
  exact (MvPolynomial.mem_homogeneousSubmodule _ _).2 h

theorem monomial_mem_twist (α : Exponent n D) :
    monomial n α.1 ∈ twistGrading (𝒜 n) (twistIndex D) ((0 : ℕ) : ℤ) := by
  change monomial n α.1 ∈ integerGrading (𝒜 n) (((0 : ℕ) : ℤ) + (D : ℤ) * ((1 : ℕ) : ℤ))
  rw [show ((0 : ℕ) : ℤ) + (D : ℤ) * ((1 : ℕ) : ℤ) = ((D : ℕ) : ℤ) by push_cast; ring]
  exact Stacks.AlgebraicGeometry.ProjTrivialization.mem_integerGrading_natCast (𝒜 n)
    (monomial_mem n D α)

/-- The global section `X^α` of the degree-`D` twist. -/
def monomialSection (α : Exponent n D) :
    moduleSections (𝒜 n) (twistGrading (𝒜 n) (twistIndex D)) ⊤ :=
  ⟨fun _ ↦ LocalizedModule.mk (monomial n α.1) 1, fun x ↦
    ⟨⊤, x.2, 𝟙 _, 0, monomial n α.1, 1, monomial_mem_twist n D α, SetLike.one_mem_graded _,
      fun y ↦ y.1.isPrime.one_notMem, fun _ ↦ rfl⟩⟩

/-- The monomial `X^α`, a homogeneous polynomial of degree `D`, as an element of degree
`D • 1`. -/
theorem monomial_mem_smul (α : Exponent n D) : monomial n α.1 ∈ 𝒜 n (D • 1) := by
  simpa using monomial_mem n D α

/-- The chart coordinate `X^α / X i ^ D`, a regular function on `D₊(X i)`. -/
def chartCoord (i : Fin (n + 1)) (α : Exponent n D) :
    Γ(projectiveSpaceAtUniverse.{0} n, chartOpen n i) :=
  AlgebraicGeometry.Proj.awayToSection (𝒜 n) (MvPolynomial.X i)
    (HomogeneousLocalization.Away.mk (𝒜 n) (X_mem_one n i) D (monomial n α.1)
      (monomial_mem_smul n D α))

theorem restrict_monomialSection (i : Fin (n + 1)) (α : Exponent n D)
    {W : (projectiveSpaceAtUniverse.{0} n).Opens} (hW : W ≤ chartOpen n i) :
    (integralTwist n D).val.map (homOfLE le_top).op
        (show (integralTwist n D).val.obj (op ⊤) from monomialSection n D α) =
      (projectiveSpaceAtUniverse.{0} n).ringCatSheaf.obj.map (homOfLE hW).op
          (show (projectiveSpaceAtUniverse.{0} n).ringCatSheaf.obj.obj (op (chartOpen n i)) from
            chartCoord n D i α) •
        (integralTwist n D).val.map (homOfLE hW).op (chartSection n D i) := by
  apply Subtype.ext
  funext x
  change LocalizedModule.mk (monomial n α.1) 1 =
    HomogeneousLocalization.val
      (((ProjectiveSpectrum.Proj.awayToSection (𝒜 n) (MvPolynomial.X i)).1
        (HomogeneousLocalization.Away.mk (𝒜 n) (X_mem_one n i) D (monomial n α.1)
          (monomial_mem_smul n D α))).val ⟨x.1, hW x.2⟩) •
      Stacks.AlgebraicGeometry.ProjTrivialization.trivializingFun (𝒜 n) (D : ℤ)
        (le_refl (chartOpen n i)) ⟨x.1, hW x.2⟩
  rw [ProjectiveSpectrum.Proj.awayToSection_apply, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk', IsLocalization.map_mk', ← Localization.mk_eq_mk']
  simp only [Stacks.AlgebraicGeometry.ProjTrivialization.trivializingFun, Int.toNat_natCast,
    Int.toNat_neg_natCast, pow_zero, RingHom.id_apply]
  change Localization.mk (monomial n α.1) 1 = Localization.mk _ _ * Localization.mk _ _
  rw [Localization.mk_mul]
  exact Localization.mk_eq_mk_iff.2 (Localization.r_of_eq (by simp [mul_comm]))

/-- On `D₊(X i)`, the coordinate of the monomial section `X^α` in the frame `X i ^ D` is the
chart function `X^α / X i ^ D`. -/
theorem chartFrame_repr_monomial (i : Fin (n + 1)) (α : Exponent n D)
    {W : (projectiveSpaceAtUniverse.{0} n).Opens} (hW : W ≤ chartOpen n i) (u : Unit) :
    (LocalFrame.frameBasis (chartFrame n D i) hW).repr
        ((integralTwist n D).val.map (homOfLE le_top).op
          (show (integralTwist n D).val.obj (op ⊤) from monomialSection n D α)) u =
      (projectiveSpaceAtUniverse.{0} n).ringCatSheaf.obj.map (homOfLE hW).op
          (show (projectiveSpaceAtUniverse.{0} n).ringCatSheaf.obj.obj (op (chartOpen n i)) from
            chartCoord n D i α) := by
  cases u
  rw [restrict_monomialSection n D i α hW, ← frameBasis_chartFrame n D i hW (),
    (LocalFrame.frameBasis (chartFrame n D i) hW).repr.map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- The exponent `D • eᵢ` of the monomial `X i ^ D`. -/
def diagExponent (i : Fin (n + 1)) : Exponent n D :=
  ⟨Pi.single i D, by rw [Finset.Nat.mem_antidiagonalTuple]; simp⟩

theorem monomial_diagExponent (i : Fin (n + 1)) :
    monomial n (diagExponent n D i).1 = MvPolynomial.X i ^ D := by
  simp only [monomial, diagExponent]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem chartCoord_diagExponent (i : Fin (n + 1)) :
    chartCoord n D i (diagExponent n D i) = 1 := by
  have h : HomogeneousLocalization.Away.mk (𝒜 n) (X_mem_one n i) D
      (monomial n (diagExponent n D i).1) (monomial_mem_smul n D _) = 1 := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
    simp only [monomial_diagExponent]
    exact Localization.mk_self (⟨MvPolynomial.X i ^ D, ⟨D, rfl⟩⟩ :
      Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) (ULift.{0} ℤ)))
  rw [chartCoord, h, map_one]

/-- On `D₊(X i)`, the frame `X i ^ D` is the restriction of the monomial section `X i ^ D`. -/
theorem restrict_monomialSection_diag (i : Fin (n + 1))
    {W : (projectiveSpaceAtUniverse.{0} n).Opens} (hW : W ≤ chartOpen n i) (u : Unit) :
    (integralTwist n D).val.map (homOfLE le_top).op
        (show (integralTwist n D).val.obj (op ⊤) from monomialSection n D (diagExponent n D i)) =
      LocalFrame.frameBasis (chartFrame n D i) hW u := by
  rw [restrict_monomialSection n D i _ hW, chartCoord_diagExponent, map_one, one_smul,
    frameBasis_chartFrame]

section Pullback

variable {S : Scheme.{0}} (f : S ⟶ projectiveSpaceAtUniverse.{0} n)

/-- The inverse image of a section of the twist under the unit of the inverse-image
adjunction. -/
abbrev pullbackSection {W : (projectiveSpaceAtUniverse.{0} n).Opens}
    (x : (integralTwist n D).val.obj (op W)) :
    ((Scheme.Modules.pullback f).obj (integralTwist n D)).val.obj (op (f ⁻¹ᵁ W)) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (integralTwist n D)).val.app (op W) x

theorem pullbackSection_restrict {W W' : (projectiveSpaceAtUniverse.{0} n).Opens} (h : W' ≤ W)
    (x : (integralTwist n D).val.obj (op W)) :
    pullbackSection n D f ((integralTwist n D).val.map (homOfLE h).op x) =
      ((Scheme.Modules.pullback f).obj (integralTwist n D)).val.map
        (homOfLE (f.preimage_mono h)).op (pullbackSection n D f x) :=
  PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (integralTwist n D)).val
    (homOfLE h).op x

/-- Over `f⁻¹ D₊(X i)`, the coordinate of the inverse image of a monomial section in the inverse
image of the frame `X i ^ D` is the inverse image of the chart function `X^α / X i ^ D`. -/
theorem pullback_chartFrame_repr_monomial (i : Fin (n + 1)) (α : Exponent n D)
    {W : (projectiveSpaceAtUniverse.{0} n).Opens} (hW : W ≤ chartOpen n i) (u : Unit) :
    (LocalFrame.frameBasis (LocalFrame.pullbackFrame f (chartFrame n D i))
        (f.preimage_mono hW)).repr
        (pullbackSection n D f ((integralTwist n D).val.map (homOfLE le_top).op
          (show (integralTwist n D).val.obj (op ⊤) from monomialSection n D α))) u =
      f.app W ((projectiveSpaceAtUniverse.{0} n).ringCatSheaf.obj.map (homOfLE hW).op
          (show (projectiveSpaceAtUniverse.{0} n).ringCatSheaf.obj.obj (op (chartOpen n i)) from
            chartCoord n D i α)) := by
  rw [LocalFrame.unit_frameBasis_pullback_repr, chartFrame_repr_monomial]

/-- Over `f⁻¹ D₊(X i)`, the inverse image of the frame `X i ^ D` is the inverse image of the
monomial section `X i ^ D`. -/
theorem pullback_monomialSection_diag (i : Fin (n + 1))
    {W : (projectiveSpaceAtUniverse.{0} n).Opens} (hW : W ≤ chartOpen n i) (u : Unit) :
    pullbackSection n D f (W := W) ((integralTwist n D).val.map (homOfLE le_top).op
        (show (integralTwist n D).val.obj (op ⊤) from monomialSection n D (diagExponent n D i))) =
      LocalFrame.frameBasis (LocalFrame.pullbackFrame f (chartFrame n D i))
        (f.preimage_mono hW) u := by
  rw [restrict_monomialSection_diag n D i hW u]
  exact LocalFrame.unit_frameBasis_pullback f (chartFrame n D i) hW u

end Pullback

end TwistFrames

end Langlands.Cohomology.ArtinComparison
