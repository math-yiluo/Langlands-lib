import Langlands.Shimura.Unitary.HarrisClozelRationalClosedTwistedOrbit
import Langlands.Shimura.Unitary.HarrisClozelSignPlaceComplement
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceDivisionProduct

/-! # Closed twisted orbits at sign translates of norm-one points

For a direct product decomposition `G₁ × G₂ ≃ G` of topological groups compatible with the
involutions, the twisted orbit of a point is the image of the product of the twisted orbits of
its two components. Hence it is closed exactly when both factor orbits are closed.

Applied to the decomposition of the adelic Harris division group at the complex place `v` of
`F`, this reduces the closedness of the adelic twisted orbit of the sign translate `s · x` of a
norm-one point `x` with closed adelic twisted orbit to the closedness of one local twisted orbit:
that of the component of `s · x` at `v` in the group of points at `v`. The sign unit is trivial
away from `v`, so `s · x` and `x` have the same component off `v`. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

namespace Langlands.TraceFormula

section ProductOrbit

variable {G₁ G₂ G : Type*} [Group G₁] [Group G₂] [Group G]
  [TopologicalSpace G₁] [TopologicalSpace G₂] [TopologicalSpace G]
  (d : G₁ × G₂ ≃ₜ* G) (θ : G ≃ₜ* G) (θ₁ : G₁ →* G₁) (θ₂ : G₂ →* G₂)
  (hθ : ∀ p : G₁ × G₂, θ (d p) = d (θ₁ p.1, θ₂ p.2))

include hθ

/-- Twisted conjugation is computed componentwise in a compatible direct product. -/
theorem twistedConj_mulEquiv_prod (q p : G₁ × G₂) :
    twistedConj θ (d q) (d p) = d (twistedConj θ₁ q.1 p.1, twistedConj θ₂ q.2 p.2) := by
  rw [twistedConj_apply, twistedConj_apply, twistedConj_apply, hθ, ← _root_.map_inv,
    ← _root_.map_mul, ← _root_.map_mul]
  rfl

/-- **The twisted orbit in a compatible direct product.** The twisted orbit of `d p` is the
image under `d` of the product of the twisted orbits of the two components of `p`. -/
theorem twistedOrbit_mulEquiv_prod (p : G₁ × G₂) :
    TwistedOrbit θ (d p) =
      d '' (Set.range (fun a : G₁ => twistedConj θ₁ a p.1) ×ˢ
        Set.range (fun b : G₂ => twistedConj θ₂ b p.2)) := by
  ext z
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨q, rfl⟩ := d.surjective g
    exact ⟨_, ⟨⟨q.1, rfl⟩, ⟨q.2, rfl⟩⟩, (twistedConj_mulEquiv_prod d θ θ₁ θ₂ hθ q p).symm⟩
  · rintro ⟨⟨a, b⟩, ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩, rfl⟩
    refine ⟨d (q₁, q₂), ?_⟩
    change twistedConj θ (d (q₁, q₂)) (d p) = d (a, b)
    rw [twistedConj_mulEquiv_prod d θ θ₁ θ₂ hθ]
    exact congrArg d (Prod.ext hq₁ hq₂)

/-- If both factor twisted orbits are closed, so is the twisted orbit in the product. -/
theorem isClosed_twistedOrbit_mulEquiv_prod (p : G₁ × G₂)
    (h₁ : IsClosed (Set.range fun a : G₁ => twistedConj θ₁ a p.1))
    (h₂ : IsClosed (Set.range fun b : G₂ => twistedConj θ₂ b p.2)) :
    IsClosed (TwistedOrbit θ (d p)) := by
  rw [twistedOrbit_mulEquiv_prod d θ θ₁ θ₂ hθ p]
  exact d.toHomeomorph.isClosedMap _ (h₁.prod h₂)

/-- A closed twisted orbit in the product has a closed second factor orbit: the latter is the
preimage of the former under the continuous slice `b ↦ d (p.1, b)`. -/
theorem isClosed_twistedOrbit_snd_of_mulEquiv_prod (p : G₁ × G₂)
    (h : IsClosed (TwistedOrbit θ (d p))) :
    IsClosed (Set.range fun b : G₂ => twistedConj θ₂ b p.2) := by
  have hs : (Set.range fun b : G₂ => twistedConj θ₂ b p.2) =
      (fun b : G₂ => d (p.1, b)) ⁻¹' TwistedOrbit θ (d p) := by
    rw [twistedOrbit_mulEquiv_prod d θ θ₁ θ₂ hθ p]
    ext b
    rw [Set.mem_preimage, d.injective.mem_set_image, Set.mem_prod]
    exact ⟨fun hb => ⟨⟨1, by simp [twistedConj_apply]⟩, hb⟩, fun hb => hb.2⟩
  rw [hs]
  exact h.preimage (d.continuous.comp (continuous_const.prodMk continuous_id))

/-- A closed twisted orbit in the product has a closed first factor orbit: the latter is the
preimage of the former under the continuous slice `a ↦ d (a, p.2)`. -/
theorem isClosed_twistedOrbit_fst_of_mulEquiv_prod (p : G₁ × G₂)
    (h : IsClosed (TwistedOrbit θ (d p))) :
    IsClosed (Set.range fun a : G₁ => twistedConj θ₁ a p.1) := by
  have hs : (Set.range fun a : G₁ => twistedConj θ₁ a p.1) =
      (fun a : G₁ => d (a, p.2)) ⁻¹' TwistedOrbit θ (d p) := by
    rw [twistedOrbit_mulEquiv_prod d θ θ₁ θ₂ hθ p]
    ext a
    rw [Set.mem_preimage, d.injective.mem_set_image, Set.mem_prod]
    exact ⟨fun ha => ⟨ha, ⟨1, by simp [twistedConj_apply]⟩⟩, fun ha => ha.1⟩
  rw [hs]
  exact h.preimage (d.continuous.comp (continuous_id.prodMk continuous_const))

end ProductOrbit

end Langlands.TraceFormula

namespace Langlands.Shimura.HarrisClozel

open NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global Langlands.JacquetLanglands
open scoped CategoryTheory.MonObj

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "AG" => AdelicGroupPoints F Gd
local notation "Nd" => normOneSubgroup F Gd
local notation "θc" => divisionAdelicInvolutionContinuous D

section PlaceProduct

variable (v : NumberField.InfinitePlace F)

omit [Algebra.IsCentral F A] in
/-- The local twisted orbit at the complex place `v` of a point `y` of the adelic Harris division
group: the orbit of the component of `y` at `v` under twisted conjugation, for the local
involution at `v`, by the group of points at `v`. -/
def divisionPlaceTwistedOrbit (y : AG) : Set (PlaceGroupPoints F Gd (.inl v)) :=
  Set.range fun a => twistedConj (divisionRealPlaceInvolution D v) a (atPlace F Gd (.inl v) y)

omit [Algebra.IsCentral F A] in
/-- The adelic twisted orbit of a point `y` of the Harris division group is the image, under the
decomposition at the complex place `v`, of the product of the local twisted orbit of the
component of `y` at `v` and the twisted orbit of its complementary component. -/
theorem twistedOrbit_divisionAdelic_placeProduct (y : AG) :
    TwistedOrbit θc y =
      placeProduct F Gd (.inl v) ''
        (Set.range (fun a => twistedConj (divisionRealPlaceInvolution D v) a
            ((placeProduct F Gd (.inl v)).symm y).1) ×ˢ
          Set.range (fun b => twistedConj (divisionRealComplementInvolution D v) b
            ((placeProduct F Gd (.inl v)).symm y).2)) := by
  have h := twistedOrbit_mulEquiv_prod (placeProduct F Gd (.inl v)) θc
    (divisionRealPlaceInvolution D v) (divisionRealComplementInvolution D v)
    (divisionAdelicInvolution_placeProduct D v) ((placeProduct F Gd (.inl v)).symm y)
  rwa [ContinuousMulEquiv.apply_symm_apply] at h

omit [Algebra.IsCentral F A] in
/-- A closed adelic twisted orbit of `y` has a closed complementary factor orbit. -/
theorem isClosed_divisionComplementTwistedOrbit (y : AG) (hy : IsClosed (TwistedOrbit θc y)) :
    IsClosed (Set.range fun b => twistedConj (divisionRealComplementInvolution D v) b
      ((placeProduct F Gd (.inl v)).symm y).2) := by
  apply isClosed_twistedOrbit_snd_of_mulEquiv_prod (placeProduct F Gd (.inl v)) θc
    (divisionRealPlaceInvolution D v) (divisionRealComplementInvolution D v)
    (divisionAdelicInvolution_placeProduct D v)
  rwa [ContinuousMulEquiv.apply_symm_apply]

omit [Algebra.IsCentral F A] in
/-- A closed adelic twisted orbit of `y` has a closed local twisted orbit at `v`. -/
theorem isClosed_divisionPlaceTwistedOrbit (y : AG) (hy : IsClosed (TwistedOrbit θc y)) :
    IsClosed (divisionPlaceTwistedOrbit D v y) := by
  have h := isClosed_twistedOrbit_fst_of_mulEquiv_prod (placeProduct F Gd (.inl v)) θc
    (divisionRealPlaceInvolution D v) (divisionRealComplementInvolution D v)
    (divisionAdelicInvolution_placeProduct D v) ((placeProduct F Gd (.inl v)).symm y)
    (by rwa [ContinuousMulEquiv.apply_symm_apply])
  exact h

omit [Algebra.IsCentral F A] in
/-- **Closedness from the two factors.** If the local twisted orbit of the component of `z` at
`v` is closed and the adelic twisted orbit of a point `y` with the same complementary component
is closed, then the adelic twisted orbit of `z` is closed. -/
theorem isClosed_divisionTwistedOrbit_of_complement {y z : AG}
    (hyz : ((placeProduct F Gd (.inl v)).symm z).2 = ((placeProduct F Gd (.inl v)).symm y).2)
    (hy : IsClosed (TwistedOrbit θc y))
    (hz : IsClosed (divisionPlaceTwistedOrbit D v z)) :
    IsClosed (TwistedOrbit θc z) := by
  rw [← (placeProduct F Gd (.inl v)).apply_symm_apply z]
  apply isClosed_twistedOrbit_mulEquiv_prod (placeProduct F Gd (.inl v)) θc
    (divisionRealPlaceInvolution D v) (divisionRealComplementInvolution D v)
    (divisionAdelicInvolution_placeProduct D v)
  · exact hz
  · rw [hyz]
    exact isClosed_divisionComplementTwistedOrbit D v y hy

end PlaceProduct

section Sign

variable (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))]

private local instance : FiniteDimensional E (D.involution.normCentralizer δ) :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ
private local instance : NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
  NumberField.of_module_finite E _

variable (w : NumberField.InfinitePlace (regularNormFixedField D.toSecondKindInvolution δ))
  (v : NumberField.InfinitePlace F)
  (hv : v.comap (algebraMap E F) = infinitePlaceBelow (K := E) w)

include hv

/-- **Closed twisted orbits at sign translates.** Let `x` be a norm-one point of the Harris
division group whose adelic twisted orbit is closed, and `s` the sign unit attached to the real
place `w` of the regular norm fixed field, lying over the complex place `v` of `F`. If the local
twisted orbit at `v` of the component of `s · x` at `v` is closed, then the adelic twisted orbit
of `s · x` is closed. -/
theorem isClosed_divisionTwistedOrbit_signTranslate (x : Nd)
    (hx : IsClosed (TwistedOrbit θc (x : AG)))
    (hloc : IsClosed
      (divisionPlaceTwistedOrbit D v (divisionRegularNormSignUnit D δ w * x : Nd).val)) :
    IsClosed (TwistedOrbit θc (divisionRegularNormSignUnit D δ w * x : Nd).val) :=
  isClosed_divisionTwistedOrbit_of_complement D v
    (divisionRegularNormSignUnit_mul_complement D δ w v hv x.val) hx hloc

/-- At a rational norm-one point `x` of the regular fibre, the adelic twisted orbit of the sign
translate `s · x` is closed as soon as the local twisted orbit at `v` of its component at `v`
is closed. -/
theorem isClosed_divisionTwistedOrbit_signTranslate_of_rational (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) {x : Nd} (hx : x ∈ rationalNormOneSubgroup F Gd)
    (hloc : IsClosed
      (divisionPlaceTwistedOrbit D v (divisionRegularNormSignUnit D δ w * x : Nd).val)) :
    IsClosed (TwistedOrbit θc (divisionRegularNormSignUnit D δ w * x : Nd).val) :=
  isClosed_divisionTwistedOrbit_signTranslate D δ w v hv x
    (isClosed_divisionTwistedOrbit_of_rational D hdiv hG hx) hloc

end Sign

end Langlands.Shimura.HarrisClozel
