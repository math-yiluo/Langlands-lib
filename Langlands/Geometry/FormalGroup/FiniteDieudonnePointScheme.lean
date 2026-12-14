import Langlands.Geometry.FormalGroup.FiniteDieudonnePointHopf
import Langlands.Geometry.FormalGroup.DieudonneCovectorReconstructionHom

/-! # The finite commutative group scheme attached to a Dieudonné module -/

noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite WithConv
open scoped CategoryTheory.MonObj

namespace Langlands.FiniteDieudonneModule

open GroupScheme.Cartier.FiniteDual GroupScheme.AffineCoordinates GroupScheme.AffineHopfMorphism

universe u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

local notation "K" => CommRingCat.of k

section Spectrum

variable (R : Type u) [CommRing R] [HopfAlgebra k R] [Coalgebra.IsCocomm k R]

local notation "G" => specGroup (CommRingCat.of k) R

private theorem spec_killed (d : ℕ) (h : ∀ a : WithConv (R →ₐ[k] R), a^d = 1) :
    d • 𝟙 G = 0 := by
  let e : WithConv (R →ₐ[k] R) ≃* ((G).X ⟶ (G).X) := Spec.mapMulEquiv (R := K) (S := R) (T := R)
  let L : (G ⟶ G) →+ Additive ((G).X ⟶ (G).X) := {
    toFun f := Additive.ofMul f.toMul.hom.hom
    map_zero' := rfl
    map_add' _ _ := rfl }
  have hL : Function.Injective L := by
    intro f g he
    apply Additive.toMul.injective
    apply Grp.hom_ext
    exact congrArg Additive.toMul he
  apply hL
  rw [map_nsmul, map_zero]
  apply Additive.toMul.injective
  change (𝟙 (G).X)^d = 1
  obtain ⟨a,ha⟩ := e.surjective (𝟙 (G).X)
  rw [← ha, ← map_pow, h, map_one]

variable [Module.Finite k R] (h : ∃ n : ℕ, ∀ a : WithConv (R →ₐ[k] R), a^(p^n) = 1)

/-- The Hopf spectrum of a finite cocommutative Hopf algebra with bounded exponent. -/
def boundedSpectrum (h : ∃ n : ℕ, ∀ a : WithConv (R →ₐ[k] R), a^(p^n) = 1) :
    FinitePGroupScheme p k where
  «G» := specGroup K R
  finite := (algSpec_finiteLocallyFree (R := K) R).1
  flat := (algSpec_finiteLocallyFree (R := K) R).2.1
  fp := (algSpec_finiteLocallyFree (R := K) R).2.2
  killed := ⟨h.choose,spec_killed R _ h.choose_spec⟩

local instance affineSpectrum (T : FinitePGroupScheme p k) : IsAffine T.G.X.left :=
  isAffine_of_isFinite T.G.toGrp

/-- Compare the original Hopf algebra with the chosen coordinates of its spectrum. -/
def spectrumCoordinates : R ≃ₐc[k] hopfAlgebra (boundedSpectrum R h).G.toGrp :=
  let e : CommHopfAlgCat.of K R ≅ hopfAlgebra (boundedSpectrum R h).G.toGrp :=
    (hopfSpec.fullyFaithful.preimageIso (hopfSpecIso (boundedSpectrum R h).G.toGrp)).unop
  CommHopfAlgCat.ofIso e

end Spectrum

variable (M : FiniteDieudonneModule p k)

set_option backward.isDefEq.respectTransparency true

private local instance pointBi : Bialgebra k M.PointRing := M.pointBialgebra
private local instance pointH : HopfAlgebra k M.PointRing := M.pointHopf
private local instance pointC : Coalgebra.IsCocomm k M.PointRing := M.pointCocomm

theorem boundedPointRing : ∃ n : ℕ, ∀ a : WithConv (M.PointRing →ₐ[k] M.PointRing),
    a^(p^n) = 1 := by
  obtain ⟨n,hn⟩ := M.killed
  exact ⟨n,M.conv_killed hn⟩

/-- The finite commutative group scheme representing the points of the module. -/
def pointScheme : FinitePGroupScheme p k :=
  boundedSpectrum (k := k) M.PointRing M.boundedPointRing

/-- Coordinates of the group scheme in terms of the point algebra. -/
def pointCoordinates : M.PointRing ≃ₐc[k] hopfAlgebra M.pointScheme.G.toGrp :=
  spectrumCoordinates (k := k) M.PointRing M.boundedPointRing

end Langlands.FiniteDieudonneModule
