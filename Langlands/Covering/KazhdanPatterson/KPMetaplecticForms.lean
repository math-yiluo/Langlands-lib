import Langlands.GroupScheme.Rational.GeneralLinearCharacterMatrices
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicGL
import Langlands.Covering.GenuineUnipotentLifts
import Langlands.Covering.GenuineCuspForms

/-!
# Metaplectic forms on the number field Kazhdan–Patterson cover

For a restricted product of local central extensions of `GL_r` over the completions of a number
field `K`, trivial on the tame integral levels, the adelic cover projects onto `GL_r(𝔸_K)`. Its
kernel is the coefficient group, which is central. When the local extensions are topological
groups, the lifted levels are open at almost every place and the local projections are local
homeomorphisms, the adelic projection is a surjective local homeomorphism. If moreover the
coefficients are killed by `n`, its kernel has exponent dividing `n`, so the unipotent radicals of
the standard maximal block parabolic subgroups have canonical continuous lifts. The exponent
condition alone does not make the projection a local homeomorphism: the local topological
hypotheses are needed. With a lift of the rational points and a character `ε` of the coefficients,
this gives the
metaplectic forms and metaplectic cusp forms of the cover. The last two sections specialize to the
covers built from the arithmetic Hilbert symbol and from the Hilbert symbol of Kazhdan and
Patterson, with their rational splittings.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

universe u

section General

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- The rational diagonal matrices map to the adelic diagonal matrices of the principal ideles. -/
theorem rational_diagonalMatrixUnits (d : Fin r → Kˣ) :
    AdelicGL.rational K r (GroupScheme.GeneralLinear.diagonalMatrixUnits K d) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
        (fun k => diagonalUnits K (d k)) := by
  ext k l
  simp [AdelicGL.rational, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- The kernel of the projection to `GL_r(𝔸_K)` is central. -/
theorem kpNumberFieldAdelicProjection_ker_commute (x : D.cocycle.Extension)
    (hx : kpNumberFieldAdelicProjection D x = 1) (y : D.cocycle.Extension) : x * y = y * x := by
  rw [(kpNumberFieldAdelicProjection_eq_one_iff D x).mp hx]
  exact (Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center D.cocycle x.left) y).symm

/-- The kernel of the projection of the adelic cover is central: the subgroup form of
`kpNumberFieldAdelicProjection_ker_commute`. -/
theorem kpNumberFieldAdelicProjection_ker_le_center :
    (kpNumberFieldAdelicProjection D).ker ≤ Subgroup.center D.cocycle.Extension := fun z hz =>
  Subgroup.mem_center_iff.mpr fun g =>
    (kpNumberFieldAdelicProjection_ker_commute D z (MonoidHom.mem_ker.mp hz) g).symm

/-- The kernel of the projection to `GL_r(𝔸_K)` is killed by `n` when the coefficients are. -/
theorem kpNumberFieldAdelicProjection_ker_pow (hA : ∀ a : A, a ^ n = 1) (x : D.cocycle.Extension)
    (hx : kpNumberFieldAdelicProjection D x = 1) : x ^ n = 1 := by
  rw [(kpNumberFieldAdelicProjection_eq_one_iff D x).mp hx, ← map_pow, hA, map_one]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)

/-- The canonical continuous lifts of the adelic unipotent radicals of the standard maximal block
parabolic subgroups to the adelic cover, for a lift `σ` of the rational points, when the
coefficients are killed by `n`. The local hypotheses `hOpen` and `hπ` make the projection a local
homeomorphism for the quotient topology `D.adelicTopology` carried by the cover. -/
def kpNumberFieldUnipotentLiftFamily (hA : ∀ a : A, a ^ n = 1)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ) :
    @UnipotentLiftFamily K _ _ r D.cocycle.Extension _ (kpNumberFieldAdelicProjection D) σ
      D.adelicTopology :=
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  UnipotentLiftFamily.ofLocalHomeomorph (kpNumberFieldAdelicProjection_surjective D)
    (kpNumberFieldAdelicProjection_ker_commute D) (Nat.pos_of_neZero n)
    (kpNumberFieldAdelicProjection_ker_pow D hA) σ hσ
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)

variable (ε : A →* ℂˣ)

/-- A metaplectic form on the adelic cover: a genuine automorphic form for the projection to
`GL_r(𝔸_K)`, the inclusion of the coefficients, the character `ε` and the lift `σ` of the rational
points, in the sense of finite vectors under the preimage of the standard maximal compact
subgroup of the archimedean group. -/
def IsKPMetaplecticForm (φ : D.cocycle.Extension → ℂ) : Prop :=
  letI := D.adelicTopology
  IsGenuineAutomorphicForm (kpNumberFieldAdelicProjection D) (inl D.cocycle) ε σ φ

/-- A smooth metaplectic form on the adelic cover: a smooth genuine automorphic form for the
projection to `GL_r(𝔸_K)`, the inclusion of the coefficients, the character `ε` and the lift `σ`
of the rational points. -/
def IsKPSmoothMetaplecticForm (φ : D.cocycle.Extension → ℂ) : Prop :=
  letI := D.adelicTopology
  IsSmoothGenuineAutomorphicForm (kpNumberFieldAdelicProjection D) (inl D.cocycle) ε σ φ

variable (hr : 0 < r)

/-- The space of metaplectic forms on the adelic cover. -/
def kpMetaplecticForms : Submodule ℂ (D.cocycle.Extension → ℂ) :=
  letI := D.adelicTopology
  genuineAutomorphicForms (kpNumberFieldAdelicProjection D) (inl D.cocycle) ε σ hr
    (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ)

theorem mem_kpMetaplecticForms (φ : D.cocycle.Extension → ℂ) :
    φ ∈ kpMetaplecticForms D hOpen hπ σ ε hr ↔ IsKPMetaplecticForm D σ ε φ :=
  Iff.rfl

/-- The space of smooth metaplectic forms on the adelic cover. -/
def kpSmoothMetaplecticForms : Submodule ℂ (D.cocycle.Extension → ℂ) :=
  letI := D.adelicTopology
  smoothGenuineAutomorphicForms (kpNumberFieldAdelicProjection D) (inl D.cocycle) ε σ hr
    (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ)

theorem mem_kpSmoothMetaplecticForms (φ : D.cocycle.Extension → ℂ) :
    φ ∈ kpSmoothMetaplecticForms D hOpen hπ σ ε hr ↔ IsKPSmoothMetaplecticForm D σ ε φ :=
  Iff.rfl

variable [CompactSpace (AdeleQuotient K)] (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

/-- A metaplectic cusp form on the adelic cover: a metaplectic form whose constant terms along
the canonical unipotent lifts vanish for every proper block shape. -/
def IsKPMetaplecticCuspForm (φ : D.cocycle.Extension → ℂ) : Prop :=
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  IsGenuineCuspForm (inl D.cocycle) ε (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) φ

/-- A smooth metaplectic cusp form on the adelic cover: a smooth metaplectic form whose constant
terms along the canonical unipotent lifts vanish for every proper block shape. -/
def IsKPSmoothMetaplecticCuspForm (φ : D.cocycle.Extension → ℂ) : Prop :=
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  IsSmoothGenuineCuspForm (inl D.cocycle) ε (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) φ

/-- The space of metaplectic cusp forms on the adelic cover. -/
def kpMetaplecticCuspForms : Submodule ℂ (D.cocycle.Extension → ℂ) :=
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  genuineCuspForms (inl D.cocycle) ε (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) hr
    (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ)

theorem mem_kpMetaplecticCuspForms (φ : D.cocycle.Extension → ℂ) :
    φ ∈ kpMetaplecticCuspForms D hOpen hπ σ ε hr hA hσ ↔
      IsKPMetaplecticCuspForm D hOpen hπ σ ε hA hσ φ :=
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  mem_genuineCuspForms (inl D.cocycle) ε (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) hr
    (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ) φ

/-- The space of smooth metaplectic cusp forms on the adelic cover. -/
def kpSmoothMetaplecticCuspForms : Submodule ℂ (D.cocycle.Extension → ℂ) :=
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  smoothGenuineCuspForms (inl D.cocycle) ε (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
    hr (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ)

theorem mem_kpSmoothMetaplecticCuspForms (φ : D.cocycle.Extension → ℂ) :
    φ ∈ kpSmoothMetaplecticCuspForms D hOpen hπ σ ε hr hA hσ ↔
      IsKPSmoothMetaplecticCuspForm D hOpen hπ σ ε hA hσ φ :=
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  mem_smoothGenuineCuspForms (inl D.cocycle) ε
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) hr
    (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ) φ

theorem kpMetaplecticCuspForms_le :
    kpMetaplecticCuspForms D hOpen hπ σ ε hr hA hσ ≤ kpMetaplecticForms D hOpen hπ σ ε hr :=
  inf_le_left

theorem kpSmoothMetaplecticCuspForms_le :
    kpSmoothMetaplecticCuspForms D hOpen hπ σ ε hr hA hσ ≤
      kpSmoothMetaplecticForms D hOpen hπ σ ε hr :=
  inf_le_left

end General

/-- Every element of the group of `n`-th roots of unity is killed by `n`. -/
private theorem rootsOfUnity_pow_eq_one {K : Type*} [CommMonoid K] {n : ℕ}
    (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

section ArithmeticSymbol

open KTheory GlobalClassFieldTheory.Reciprocity

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)

variable {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))
  [∀ v, TopologicalSpace ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
    Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph
    (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  (ε : rootsOfUnity n K →* ℂˣ) (hr : 0 < r)

/-- The metaplectic forms on the cover built from the arithmetic Hilbert symbol, invariant under
its rational splitting. -/
def kpNumberFieldMetaplecticForms :
    Submodule ℂ ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension → ℂ) :=
  kpMetaplecticForms (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) hOpen hπ
    (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) ε hr

/-- The smooth metaplectic forms on the cover built from the arithmetic Hilbert symbol. -/
def kpNumberFieldSmoothMetaplecticForms :
    Submodule ℂ ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension → ℂ) :=
  kpSmoothMetaplecticForms (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) hOpen hπ
    (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) ε hr

variable [CompactSpace (AdeleQuotient K)]

/-- The metaplectic cusp forms on the cover built from the arithmetic Hilbert symbol. -/
def kpNumberFieldMetaplecticCuspForms :
    Submodule ℂ ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension → ℂ) :=
  kpMetaplecticCuspForms (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) hOpen hπ
    (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) ε hr
    rootsOfUnity_pow_eq_one
    (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)

/-- The smooth metaplectic cusp forms on the cover built from the arithmetic Hilbert symbol. -/
def kpNumberFieldSmoothMetaplecticCuspForms :
    Submodule ℂ ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension → ℂ) :=
  kpSmoothMetaplecticCuspForms (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) hOpen hπ
    (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) ε hr
    rootsOfUnity_pow_eq_one
    (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)

end ArithmeticSymbol

namespace WeilHilbertSymbol

open KTheory GlobalClassFieldTheory.Reciprocity

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)

variable {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))
  [∀ v, TopologicalSpace ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
    Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph
    (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  (ε : rootsOfUnity n K →* ℂˣ) (hr : 0 < r)

/-- The metaplectic forms on the cover built from the Hilbert symbol of Kazhdan and Patterson,
invariant under its rational splitting. -/
def kpNumberFieldMetaplecticForms :
    Submodule ℂ ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension → ℂ) :=
  kpMetaplecticForms (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) hOpen hπ
    (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) ε hr

/-- The smooth metaplectic forms on the cover built from the Hilbert symbol of Kazhdan and
Patterson. -/
def kpNumberFieldSmoothMetaplecticForms :
    Submodule ℂ ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension → ℂ) :=
  kpSmoothMetaplecticForms (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) hOpen hπ
    (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) ε hr

variable [CompactSpace (AdeleQuotient K)]

/-- The metaplectic cusp forms on the cover built from the Hilbert symbol of Kazhdan and
Patterson. -/
def kpNumberFieldMetaplecticCuspForms :
    Submodule ℂ ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension → ℂ) :=
  kpMetaplecticCuspForms (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) hOpen hπ
    (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) ε hr
    rootsOfUnity_pow_eq_one
    (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)

/-- The smooth metaplectic cusp forms on the cover built from the Hilbert symbol of Kazhdan and
Patterson. -/
def kpNumberFieldSmoothMetaplecticCuspForms :
    Submodule ℂ ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension → ℂ) :=
  kpSmoothMetaplecticCuspForms (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) hOpen hπ
    (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) ε hr
    rootsOfUnity_pow_eq_one
    (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
