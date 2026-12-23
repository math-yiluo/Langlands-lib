import Langlands.Stabilization.Singular.CocycleLocalization
import Langlands.Stabilization.Singular.FiniteExpansion

/-! # The image of the two cohomology kernels under (6.4.1) -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Singular

open GroupScheme Global Elliptic Endoscopy Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace SemisimpleDatum

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (r : SemisimpleDatum F G) (γA : AdelicGroupPoints F G)

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "act" => TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F)
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "W" => Subtype (NumberField.InfinitePlace.IsReal (K := F))
local notation "fin" => AdelicSpecialization.finite (F := F)
local notation "arch" => AdelicSpecialization.real (F := F)

/-- The local maps (1.2.1) for the centralizers in the derived and full groups,
used only on cocycles taking values in these centralizers. -/
structure LocalEvaluations (v : AdelicSpecialization F) where
  derived : v.Cochain r.D → r.LocalCharacters v.decomp
  full : v.Cochain G → (Components ((centreAction r.hH).comp v.decomp) →* ℂˣ)

/-- Pointedness, invariance on cohomology and naturality for the normal inclusion. -/
structure LocalDualityAt (v : AdelicSpecialization F) (L : r.LocalEvaluations v) : Prop where
  derived_one : ∀ b, v.IsCentralizing r.d γA b → v.CentralBoundary r.d γA b → L.derived b = 1
  full_one : ∀ b, v.IsCentralizing (𝟙 G) γA b → v.CentralBoundary (𝟙 G) γA b → L.full b = 1
  congr : ∀ b b', v.IsCentralizing r.d γA b → v.IsCentralizing r.d γA b' →
    v.Equivalent r.d γA b b' → L.derived b = L.derived b'
  natural : ∀ b, v.IsCentralizing r.d γA b → ∀ y,
    L.full (v.push r.d b) (component _ y) =
      L.derived b (component _ (localProjection r.hH r.hJ r.j v.decomp y))

/-- The additional finite-place parts of Theorem 1.2, including the vanishing
for the simply connected group. -/
structure FiniteDualityAt (v : V) (L : r.LocalEvaluations (fin v)) : Prop where
  realize : ∀ u, ∃ b, (fin v).IsCentralizing r.d γA b ∧ L.derived b = u
  detect : ∀ b, (fin v).IsCentralizing (𝟙 G) γA b → L.full b = 1 →
    (fin v).CentralBoundary (𝟙 G) γA b
  kneser : ∀ b : (fin v).Cochain r.D, (fin v).IsCocycle b → (fin v).Boundary b

/-- Direct sum assertions of §2.3 for the derived centralizer, the full centralizer
and the simply connected group, on ordinary cocycle representatives. -/
structure CentralizerDirectSum : Prop where
  support : ∀ b, IsCentralizingCocycle r.d γA b → ∃ S : Finset V,
    ∀ v ∉ S, (fin v).CentralBoundary r.d γA ((fin v).localize b)
  realize : ∀ (S : Finset V) (a : ∀ v : S, (fin v.val).Cochain r.D),
    (∀ v, (fin v.val).IsCentralizing r.d γA (a v)) →
    ∃ b, IsCentralizingCocycle r.d γA b ∧
      (∀ v : S, (fin v.val).Equivalent r.d γA ((fin v.val).localize b) (a v)) ∧
      (∀ v ∉ S, (fin v).CentralBoundary r.d γA ((fin v).localize b)) ∧
      ∀ w : W, (arch w).CentralBoundary r.d γA ((arch w).localize b)
  full : ∀ b, IsCentralizingCocycle (𝟙 G) γA b →
    (∀ v, (fin v).CentralBoundary (𝟙 G) γA ((fin v).localize b)) →
    (∀ w, (arch w).CentralBoundary (𝟙 G) γA ((arch w).localize b)) →
    ∃ t : OverAdeles F G,
      let y := TensorGaloisPoint.extend F (AlgebraicClosure F) (Adeles F) G γA
      t * y * t⁻¹ = y ∧ ∀ σ, b σ = t⁻¹ * act G σ t
  ambient : ∀ b : Γ → OverAdeles F r.D, IsGeometricAdelicCocycle b →
    (∀ v, (fin v).Boundary ((fin v).localize b)) →
    (∀ w, (arch w).Boundary ((arch w).localize b)) →
    ∃ t : OverAdeles F r.D, ∀ σ, b σ = t⁻¹ * act r.D σ t

/-- Local evaluations at the noncomplex places. -/
structure PlaceEvaluations where
  finite : ∀ v : V, r.LocalEvaluations (fin v)
  real : ∀ w : W, r.LocalEvaluations (arch w)

variable {hI : IsConnectedReductive r.I}
  (e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI))
  (E : AdelicEvaluations hI) (L : r.PlaceEvaluations)

/-- Duality inputs at the three groups. The last field is the definition of
(2.3.1) in the relative coordinates for (6.4.1). -/
structure KernelDualityLaws : Prop where
  direct : r.CentralizerDirectSum γA
  localFinite : ∀ v, r.LocalDualityAt γA (fin v) (L.finite v)
  localReal : ∀ w, r.LocalDualityAt γA (arch w) (L.real w)
  padic : ∀ v, r.FiniteDualityAt γA v (L.finite v)
  evaluation : ∀ (c : TransporterChart r.d r.geometricPoint r.I) g z,
    r.Compatible c → c.IsRepresentative γA g z → ∀ b, IsTwistedAdelicCocycle z b →
    let a := r.untwist c g b
    ∀ S : Finset V, (∀ v ∉ S, (fin v).CentralBoundary r.d γA ((fin v).localize a)) →
    ∀ x, E.twisted z b (e (component _ x)) =
      (∏ v : S, r.localValue _ ((L.finite v.val).derived ((fin v.val).localize a)) x) *
      ∏ w : W, r.localValue _ ((L.real w).derived ((arch w).localize a)) x

end SemisimpleDatum

/-- Equality of the image of the intersection of (6.6.2) and (6.6.3) with the kernel
of (6.5.1), under the specialized cohomological duality hypotheses. -/
def KernelDualityStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G) (γA : AdelicGroupPoints F G) {hI : IsConnectedReductive r.I}
    (e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI))
    (E : AdelicEvaluations hI) (L : r.PlaceEvaluations), r.KernelDualityLaws γA e E L →
    ∀ (c : TransporterChart r.d r.geometricPoint r.I) g z,
    r.Compatible c → c.IsRepresentative γA g z → ∀ o,
      o ∈ E.twisted z '' r.kernelIntersection γA c g z ↔ r.obstructionProjection e o = 1

end Langlands.Stabilization.Singular
