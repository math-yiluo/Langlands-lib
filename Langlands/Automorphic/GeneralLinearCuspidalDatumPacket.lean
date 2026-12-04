import Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationStatement
import Langlands.Global.Factors.CuspidalPairEisensteinSeries

/-! # Pseudo-Eisenstein packets of a cuspidal datum of `GL_n`

For a block shape with blocks of sizes `d j + 1` and cuspidal realizations `S j` of the blocks,
this module defines the smooth `K`-finite sections induced from the tensor product of the `S j`,
the height vector of the block parabolic, the pseudo-Eisenstein packet of a section and a
compactly supported profile of the heights modulo the centre, and the closed span of the `L²`
classes of these packets in canonical `L²([GL_n])`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme MeasureTheory NumberField
open Langlands.Global.AdelicBlockParabolic Langlands.Global.AdelicBlockDeterminantCharacter
  Langlands.Global.PrimitiveAdelicHeight
open scoped CategoryTheory.MonObj NNReal

private local instance (F : Type) [Field F] (n : ℕ) :
    AlgebraicGeometry.IsAffine
      (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type) [Field F] (n : ℕ) :
    AlgebraicGeometry.LocallyOfFiniteType
      (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

/-- The standard block shape of `GL_n` whose blocks have the sizes `d j + 1`. -/
def cuspidalDatumShape {n k : ℕ} (d : Fin k → ℕ) (h : ∑ j, (d j + 1) = n) :
    GeneralLinear.BlockShape n :=
  ⟨k, fun j => d j + 1, fun _ => Nat.succ_pos _, h⟩

variable {F : Type} [Field F] [NumberField F] {n k : ℕ} (d : Fin k → ℕ)
  (hd : ∑ j, (d j + 1) = n)

local notation "B" => cuspidalDatumShape d hd

/-- **Sections of a cuspidal datum.** `φ` is a smooth, right `K`-finite function on `GL_n(𝔸)`,
left invariant under the unipotent radical of the block parabolic, whose Levi slices at the
points of the standard maximal compact subgroup, divided by the half modulus, are finite linear
combinations of products of forms of the realizations `S j`. -/
def IsCuspidalDatumSection [CompactSpace (AdeleQuotient F)]
    (S : ∀ j, CuspidalOperatorRealization F (d j)) (φ : AdelicGL F n → ℂ) : Prop :=
  (∀ b : FiniteAdelicGL F n,
    (fun a => φ (AdelicGL.pair F n a b)) ∈ ArchimedeanGL.smoothFunctions F n) ∧
  (∃ J : OpenSubgroup (FiniteAdelicGL F n),
    ∀ (j : J) (g : AdelicGL F n), φ (g * AdelicGL.ofFinite F n j.val) = φ g) ∧
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range
    (fun k : standardCompact F n => fun g => φ (g * k.val)))) ∧
  (∀ (u : (B).unipotentSubgroup (Adeles F)) (g : AdelicGL F n), φ (u.val * g) = φ g) ∧
  ∀ k : standardCompact F n,
    (fun m : FullLevi F B =>
      ((leviHalfCharacter F B m : ℂˣ) : ℂ)⁻¹ * φ ((B).leviEmbedding (Adeles F) m * k.val)) ∈
      Submodule.span ℂ (Set.range fun v : ∀ j, (S j).Space =>
        fun m : FullLevi F B =>
          ∏ j, ContinuousRationalFunctions.evaluate F (d j + 1)
            ((S j).realization.toContinuous (v j)) (m j))

private theorem exists_cuspidalDatum_factor (g : AdelicGL F n) :
    ∃ p : Full F B, ∃ k ∈ standardCompact F n, p.val * k = g := by
  obtain ⟨p, k, hg, hp, hk⟩ := exists_isStandardIwasawaFactorization F n g
  exact ⟨⟨p, (B).upperTriangularSubgroup_le_parabolic (Adeles F) hp⟩, k, hk, hg.symm⟩

/-- The height vector of the block parabolic: for `g = p k` with `p` in the block parabolic and
`k` in the standard maximal compact subgroup, the logarithms of the idelic norms of the
determinants of the diagonal blocks of `p`. -/
def cuspidalDatumHeight (g : AdelicGL F n) : Fin k → ℝ :=
  let p := (exists_cuspidalDatum_factor d hd g).choose
  fun j => Real.log ((blockDeterminantNorm F B j ((B).leviProjection (Adeles F) p) : ℝ≥0) : ℝ)

/-- The projection of a height vector along the central direction `(d j + 1)_j` onto the
hyperplane of vectors with coordinate sum zero. -/
def cuspidalDatumCentreProjection (x : Fin k → ℝ) : Fin k → ℝ :=
  x - ((∑ j, x j) / (∑ j, ((d j + 1 : ℕ) : ℝ))) • fun j => ((d j + 1 : ℕ) : ℝ)

/-- **Pseudo-Eisenstein packet.** The sum over `P(F) \ GL_n(F)` of the section `φ` multiplied by
the profile `h₀` of the projected height. -/
def cuspidalDatumPacket (φ : AdelicGL F n → ℂ) (h₀ : (Fin k → ℝ) → ℂ) (g : AdelicGL F n) : ℂ :=
  ∑' c : Quotient (QuotientGroup.rightRel ((B).parabolic F)),
    let x := AdelicGL.rational F n (Quotient.out c) * g
    h₀ (cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd x)) * φ x

section Space

variable (F) (r : ℕ)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)

/-- **The packet space of a cuspidal datum.** The closed span in canonical `L²([GL_{r+1}])` of the
classes of continuous rational-invariant functions that coincide with a pseudo-Eisenstein packet
of a section of the datum and of a smooth compactly supported profile. -/
def cuspidalDatumPacketSpace [CompactSpace (AdeleQuotient F)] (d : Fin k → ℕ)
    (hd : ∑ j, (d j + 1) = r + 1) (S : ∀ j, CuspidalOperatorRealization F (d j)) :
    Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F GLG)) :=
  (Submodule.span ℂ {y | ∃ (φ : AdelicGL F (r + 1) → ℂ) (h₀ : (Fin k → ℝ) → ℂ)
      (f : ContinuousRationalFunctions F (r + 1)),
      IsCuspidalDatumSection d hd S φ ∧ ContDiff ℝ (⊤ : ℕ∞) h₀ ∧ HasCompactSupport h₀ ∧
      (∀ g, ContinuousRationalFunctions.evaluate F (r + 1) f g = cuspidalDatumPacket d hd φ h₀ g) ∧
      IsCanonicalGeneralLinearFormClass F r y f}).topologicalClosure

end Space

end Langlands.Automorphic.DiscreteHeckeIsolation
