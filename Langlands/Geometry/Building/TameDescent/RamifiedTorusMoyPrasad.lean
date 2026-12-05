import Langlands.Geometry.Building.TorusFiltration.InducedLieCharacterDepth
import Langlands.Geometry.Building.TameDescent.RamifiedCharacterRelation
import Langlands.Geometry.Building.TameDescent.RamifiedTorusFiltration
import Langlands.Geometry.Building.KPMoyPrasadProductHom

/-! # The torus Moy–Prasad comparison under ramified scalar extension

For a finite extension `L/F` of non-archimedean local fields with ramification index `e`
and the maximal unramified extensions `K → K'`, the weakly induced torus comparison of
Kaletha–Prasad Proposition B.6.9 (`moyPrasadWeaklyInducedTorusHom`) at depths
`0 < r ≤ s ≤ 2r` over `F` and at depths `0 < n ≤ m ≤ 2n` over `L` commutes with scalar
extension of points and tangent vectors (`MaximalUnramified.torusRationalExtend`,
`MaximalUnramified.torusLieExtend`) when `m ≤ e·s`, provided the torus has an induced
power factorization whose induced torus stays induced over `K'`
(`RamifiedTorusMoyPrasadCommutesStatement`, proved by `ramifiedTorusMoyPrasadCommutes`).

The proof first treats an arbitrary pair of point and tangent maps that carries the
first-order character relation `TorusMoyPrasadCharacterRelation` from depth `s` to depth
`c·s` (section `Transport`), and then specializes it to scalar extension, where the
relation transport is `MaximalUnramified.torusMoyPrasadCharacterRelation_ramified`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped NNReal CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.GroupScheme.GenericLie

variable (R : Type u) {K : Type u} [CommRing R] [Field K] [Algebra R K]
  (S L : Type u) [CommRing S] [Field L] [Algebra S L] [Algebra K L]
  {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- Scalar extension of tangent vectors commutes with differentials. -/
theorem baseChangeMap_map (f : G ⟶ H) (X : GenericLie R G) :
    baseChangeMap R S L H (map R f X) =
      map S ((GroupScheme.baseChange (Spec.algebraMap K L)).map f) (baseChangeMap R S L G X) := by
  simp only [map_apply, baseChangeMap_apply, LinearEquiv.apply_symm_apply]
  exact congrArg (fun z => (equiv S ((GroupScheme.baseChange (Spec.algebraMap K L)).obj H)).symm
      (Additive.ofMul z))
    (@Lie.kernelFieldExtension_target K L _ _ _ G H f (equiv R G X).toMul)

end Langlands.GroupScheme.GenericLie

namespace Langlands.Geometry.Building

open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable

/-- The first-order character relation is inherited by smaller depths. -/
theorem TorusMoyPrasadCharacterRelation.mono {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
    [IsAffineHom T.toGrp.X.hom] {s t : ℝ≥0} {g : rationalPoints T.toGrp}
    {X : GenericLie (fixedFieldIntegers F) T.toGrp}
    (h : TorusMoyPrasadCharacterRelation F T s g X) (hts : t ≤ s) :
    TorusMoyPrasadCharacterRelation F T t g X := fun χ =>
  le_trans (by exact_mod_cast hts) (h χ)

section Transport

attribute [local irreducible] minimalCongruentMoyPrasadOfInduced
  minimalCongruentMoyPrasadOfWeaklyInduced

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- If a point map `P` and an additive tangent map `d` carry the depth-`s`
first-order character relation of an induced torus `U` to the depth-`c·s`
relation of an induced torus `V`, for every `s`, then `d` maps the depth-`s`
Lie lattice of `U` into the depth-`c·s` Lie lattice of `V`, for positive
`c` and `s`. -/
theorem map_mem_minimalCongruentLie_of_relationTransport
    (U : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine U.X.left]
    (V : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField L)))) [IsAffine V.X.left]
    (hU : IsInducedTorus U) (hV : IsInducedTorus V) {c : ℝ≥0} (hc : 0 < c)
    (P : rationalPoints U.toGrp → rationalPoints V.toGrp)
    (d : GenericLie (fixedFieldIntegers F) U.toGrp →+ GenericLie (fixedFieldIntegers L) V.toGrp)
    (hrel : ∀ (s : ℝ≥0) (g : rationalPoints U.toGrp) (X : GenericLie (fixedFieldIntegers F) U.toGrp),
      TorusMoyPrasadCharacterRelation F U s g X →
        TorusMoyPrasadCharacterRelation L V (c * s) (P g) (d X))
    {s : ℝ≥0} (hs : 0 < s) {X : GenericLie (fixedFieldIntegers F) U.toGrp}
    (hX : X ∈ minimalCongruentLie F U hU.isTorus s) :
    d X ∈ minimalCongruentLie L V hV.isTorus (c * s) := by
  have h1 := hrel s 1 X (torusMoyPrasadCharacterRelation_one_of_mem F U hU hs hX)
  have h0 := hrel s 1 0 (torusMoyPrasadCharacterRelation_one_of_mem F U hU hs
    (zero_mem (minimalCongruentLie F U hU.isTorus s)))
  have h := sub_mem_minimalCongruentLie_of_induced_characterRelation L V hV (mul_pos hc hs)
    (P 1) (d X) (d 0) h1 h0
  rw [map_zero, sub_zero] at h
  exact h

/-- The induced Moy–Prasad comparison is compatible with a relation-carrying
pair `(P, d)`: if the depth-`(r, s)` comparison of an induced torus `U` sends
the class of `q` to the class of `Z`, then the depth-`(n, m)` comparison of an
induced torus `V` sends the class of `P q` to the class of `d Z`, provided
`(P, d)` carries depth-`s` relations to depth-`c·s` relations and `m ≤ c·s`. -/
theorem minimalCongruentMoyPrasadOfInduced_of_relationTransport
    (U : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine U.X.left]
    (V : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField L)))) [IsAffine V.X.left]
    (hU : IsInducedTorus U) (hV : IsInducedTorus V) {c : ℝ≥0} (hc : 0 < c)
    (P : rationalPoints U.toGrp → rationalPoints V.toGrp)
    (d : GenericLie (fixedFieldIntegers F) U.toGrp →+ GenericLie (fixedFieldIntegers L) V.toGrp)
    (hrel : ∀ (s : ℝ≥0) (g : rationalPoints U.toGrp) (X : GenericLie (fixedFieldIntegers F) U.toGrp),
      TorusMoyPrasadCharacterRelation F U s g X →
        TorusMoyPrasadCharacterRelation L V (c * s) (P g) (d X))
    {r s n m : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hn : 0 < n) (hnm : n ≤ m) (hm : m ≤ 2 * n) (hmc : m ≤ c * s)
    (q : minimalCongruentPoints F U hU.isTorus r) (q' : minimalCongruentPoints L V hV.isTorus n)
    (hq : q'.val = P q.val)
    (Z : minimalCongruentLie F U hU.isTorus r) (Z' : minimalCongruentLie L V hV.isTorus n)
    (hZ : Z'.val = d Z.val)
    (h : minimalCongruentMoyPrasadOfInduced F U hU r s hr hrs hs (QuotientGroup.mk q) =
      Multiplicative.ofAdd (Submodule.Quotient.mk Z)) :
    minimalCongruentMoyPrasadOfInduced L V hV n m hn hnm hm (QuotientGroup.mk q') =
      Multiplicative.ofAdd (Submodule.Quotient.mk Z') := by
  have hs₀ : 0 < s := hr.trans_le hrs
  have hm₀ : 0 < m := hn.trans_le hnm
  refine Exists.elim
    (minimalCongruentMoyPrasadOfInduced_characterRepresentative F U hU hr hrs hs q)
    (fun Z₀ h₀ => Exists.elim
      (minimalCongruentMoyPrasadOfInduced_characterRepresentative L V hV hn hnm hm q')
      (fun Z₁ h₁ => ?_))
  have hZ₀ := h₀.1
  have hc₀ := h₀.2
  have hZ₁ := h₁.1
  have hc₁ := h₁.2
  have hdiff₀ : Z - Z₀ ∈ (minimalCongruentLie F U hU.isTorus s).comap
      (minimalCongruentLie F U hU.isTorus r).subtype :=
    (Submodule.Quotient.eq _).mp (Multiplicative.ofAdd.injective (h.symm.trans hZ₀))
  have hdiff : Z.val - Z₀.val ∈ minimalCongruentLie F U hU.isTorus s := hdiff₀
  have hup : d Z.val - d Z₀.val ∈ minimalCongruentLie L V hV.isTorus m := by
    have h2 := minimalCongruentLie_antitone L V hV.isTorus hmc
      (map_mem_minimalCongruentLie_of_relationTransport U V hU hV hc P d hrel hs₀ hdiff)
    rw [map_sub] at h2
    exact h2
  have hrel₀ : TorusMoyPrasadCharacterRelation L V m q'.val (d Z₀.val) := by
    rw [hq]
    exact (hrel s q.val Z₀.val hc₀).mono hmc
  have huniq := sub_mem_minimalCongruentLie_of_induced_characterRelation L V hV hm₀
    q'.val Z₁.val (d Z₀.val) hc₁ hrel₀
  have hfin : Z₁.val - Z'.val ∈ minimalCongruentLie L V hV.isTorus m := by
    have h2 := sub_mem huniq hup
    rw [sub_sub_sub_cancel_right, ← hZ] at h2
    exact h2
  have hfin₀ : Z₁ - Z' ∈ (minimalCongruentLie L V hV.isTorus m).comap
      (minimalCongruentLie L V hV.isTorus n).subtype := hfin
  have hmk : (Submodule.Quotient.mk Z₁ : minimalCongruentLieQuotient L V hV.isTorus n m) =
      Submodule.Quotient.mk Z' := (Submodule.Quotient.eq _).mpr hfin₀
  exact hZ₁.trans (congrArg Multiplicative.ofAdd hmk)

set_option maxHeartbeats 400000 in
/-- The weakly induced Moy–Prasad comparisons of two tori commute with a pair
`(P_T, d_T)` of point and tangent maps, given factorizations through induced
tori `U` and `U₂` and a relation-carrying pair `(P_U, d_U)` between them that
is compatible with the two inclusions. The depths satisfy
`0 < r ≤ s ≤ 2r`, `0 < n ≤ m ≤ 2n` and `m ≤ c·s`. -/
theorem moyPrasadWeaklyInducedTorusHom_commutes_of_relationTransport
    (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp) (hWeak : IsWeaklyInducedTorus F T)
    (D : WeaklyInducedFactorization F T) [IsAffine D.induced.X.left]
    (T₂ : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField L)))) [IsAffine T₂.X.left]
    (hT₂ : IsTorus T₂.toGrp) (hWeak₂ : IsWeaklyInducedTorus L T₂)
    (D₂ : WeaklyInducedFactorization L T₂) [IsAffine D₂.induced.X.left]
    {c : ℝ≥0} (hc : 0 < c)
    (PT : rationalPoints T.toGrp →* rationalPoints T₂.toGrp)
    (dT : GenericLie (fixedFieldIntegers F) T.toGrp →+ GenericLie (fixedFieldIntegers L) T₂.toGrp)
    (PU : rationalPoints D.induced.toGrp → rationalPoints D₂.induced.toGrp)
    (dU : GenericLie (fixedFieldIntegers F) D.induced.toGrp →+
      GenericLie (fixedFieldIntegers L) D₂.induced.toGrp)
    (hP : ∀ g : rationalPoints T.toGrp,
      PU (rationalPoints.map (CommGroupScheme.groupHom D.inclusion) g) =
        rationalPoints.map (CommGroupScheme.groupHom D₂.inclusion) (PT g))
    (hd : ∀ X : GenericLie (fixedFieldIntegers F) T.toGrp,
      dU (GenericLie.map (fixedFieldIntegers F) (CommGroupScheme.groupHom D.inclusion) X) =
        GenericLie.map (fixedFieldIntegers L) (CommGroupScheme.groupHom D₂.inclusion) (dT X))
    (hrel : ∀ (s : ℝ≥0) (g : rationalPoints D.induced.toGrp)
      (X : GenericLie (fixedFieldIntegers F) D.induced.toGrp),
      TorusMoyPrasadCharacterRelation F D.induced s g X →
        TorusMoyPrasadCharacterRelation L D₂.induced (c * s) (PU g) (dU X))
    {r s n m : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hn : 0 < n) (hnm : n ≤ m) (hm : m ≤ 2 * n) (hmc : m ≤ c * s) :
    MoyPrasadHom.Commutes PT dT (moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak)
      (moyPrasadWeaklyInducedTorusHom L T₂ hT₂ hn hnm hm hWeak₂) := by
  intro g g' hg X Y hY hφ
  have hU := D.isInduced
  have hU₂ := D₂.isInduced
  let X₀ : minimalCongruentLie F T hT r := ⟨X.1, X.2⟩
  let Y₀ : minimalCongruentLie L T₂ hT₂ n := ⟨Y.1, Y.2⟩
  -- the downstairs comparison through the factorization `D`
  have hx : D.moyPrasadAddEquiv F T hT r s hr hrs hs (Additive.ofMul (QuotientGroup.mk g)) =
      Submodule.Quotient.mk X₀ := by
    have h1 := congrArg (fun (E : minimalCongruentQuotient F T hT r s ≃*
        Multiplicative (minimalCongruentLieQuotient F T hT r s)) => (E (QuotientGroup.mk g)).toAdd)
      (minimalCongruentMoyPrasadOfWeaklyInduced_eq_factorization F T hT r s hr hrs hs hWeak D)
    exact h1.symm.trans (congrArg Multiplicative.toAdd hφ)
  have hsq := WeaklyInducedFactorization.moyPrasadAddEquiv_square F T hT r s hr hrs hs D
    (Additive.ofMul (QuotientGroup.mk g))
  have hsq' := hsq.symm.trans
    (congrArg (minimalCongruentLieQuotientMap F hT hU.isTorus D.inclusion r s) hx)
  let q := minimalCongruentPointsMap F hT hU.isTorus D.inclusion r g
  let Z : minimalCongruentLie F D.induced hU.isTorus r :=
    ⟨GenericLie.map (fixedFieldIntegers F) (CommGroupScheme.groupHom D.inclusion) X.1,
      map_minimalCongruentLie_le F T hT hU.isTorus D.inclusion r
        (Submodule.mem_map_of_mem X.2)⟩
  have hdown : minimalCongruentMoyPrasadOfInduced F D.induced hU r s hr hrs hs
      (QuotientGroup.mk q) = Multiplicative.ofAdd (Submodule.Quotient.mk Z) :=
    congrArg Multiplicative.ofAdd hsq'
  -- the upstairs comparison on the induced torus
  let q' := minimalCongruentPointsMap L hT₂ hU₂.isTorus D₂.inclusion n g'
  let Z' : minimalCongruentLie L D₂.induced hU₂.isTorus n :=
    ⟨GenericLie.map (fixedFieldIntegers L) (CommGroupScheme.groupHom D₂.inclusion) Y.1,
      map_minimalCongruentLie_le L T₂ hT₂ hU₂.isTorus D₂.inclusion n
        (Submodule.mem_map_of_mem Y.2)⟩
  have hq : q'.val = PU q.val :=
    (congrArg (rationalPoints.map (CommGroupScheme.groupHom D₂.inclusion)) hg).trans
      (hP g.val).symm
  have hZ : Z'.val = dU Z.val :=
    (congrArg (GenericLie.map (fixedFieldIntegers L) (CommGroupScheme.groupHom D₂.inclusion))
      hY).trans (hd X.1).symm
  have hup := minimalCongruentMoyPrasadOfInduced_of_relationTransport D.induced D₂.induced
    hU hU₂ hc PU dU hrel hr hrs hs hn hnm hm hmc q q' hq Z Z' hZ hdown
  -- back to `T₂` through the factorization `D₂`
  have hsq₂ := WeaklyInducedFactorization.moyPrasadAddEquiv_square L T₂ hT₂ n m hn hnm hm D₂
    (Additive.ofMul (QuotientGroup.mk g'))
  have h3 : minimalCongruentLieQuotientMap L hT₂ hU₂.isTorus D₂.inclusion n m
        (D₂.moyPrasadAddEquiv L T₂ hT₂ n m hn hnm hm (Additive.ofMul (QuotientGroup.mk g'))) =
      minimalCongruentLieQuotientMap L hT₂ hU₂.isTorus D₂.inclusion n m
        (Submodule.Quotient.mk Y₀) :=
    hsq₂.trans (congrArg Multiplicative.toAdd hup)
  have h4 := WeaklyInducedFactorization.inclusion_lieQuotient_injective L T₂ hT₂ n m D₂ h3
  have h5 := congrArg (fun (E : minimalCongruentQuotient L T₂ hT₂ n m ≃*
      Multiplicative (minimalCongruentLieQuotient L T₂ hT₂ n m)) => E (QuotientGroup.mk g'))
    (minimalCongruentMoyPrasadOfWeaklyInduced_eq_factorization L T₂ hT₂ n m hn hnm hm hWeak₂ D₂)
  exact h5.trans (congrArg Multiplicative.ofAdd h4)

end Transport

namespace MaximalUnramified

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (L : IntermediateField F (SeparableClosure F))
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra (inertiaFixedField F) (inertiaFixedField L)]

local notation "O" => fixedFieldIntegers F
local notation "O'" => fixedFieldIntegers L
local notation "K" => inertiaFixedField F
local notation "K'" => inertiaFixedField L

/-- Scalar extension of tangent vectors commutes with differentials of
homomorphisms of commutative group schemes. -/
theorem baseChangeMap_groupHom {T U : CommGroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom T.toGrp.X.hom] [IsAffineHom U.toGrp.X.hom] (f : T ⟶ U)
    (X : GenericLie O T.toGrp) :
    GenericLie.baseChangeMap O O' K' U.toGrp (GenericLie.map O (CommGroupScheme.groupHom f) X) =
      GenericLie.map O'
        (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (baseMap K K')).map f))
        (GenericLie.baseChangeMap O O' K' T.toGrp X) :=
  GenericLie.baseChangeMap_map O O' K' (CommGroupScheme.groupHom f) X

/-- Scalar extension of rational points commutes with homomorphisms of
commutative group schemes. -/
theorem rationalExtend_groupHom {T U : CommGroupScheme (Spec (CommRingCat.of K))} (f : T ⟶ U)
    (g : rationalPoints T.toGrp) :
    rationalExtend K K' U.toGrp (rationalPoints.map (CommGroupScheme.groupHom f) g) =
      rationalPoints.map
        (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (baseMap K K')).map f))
        (rationalExtend K K' T.toGrp g) :=
  rationalExtend_map K K' (CommGroupScheme.groupHom f) g

local notation "T'" T => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (baseMap K K')) T

/-- Scalar extension of rational points of a commutative group scheme over `K`,
`T(K) → T(K')`, with values in the rational points of the base change `T_{K'}`
as a commutative group scheme. -/
def torusRationalExtend (T : CommGroupScheme (Spec (CommRingCat.of K))) :
    rationalPoints T.toGrp →* rationalPoints (T' T).toGrp :=
  rationalExtend K K' T.toGrp

/-- Scalar extension of tangent vectors of a commutative group scheme over `K`,
`Lie(T) → Lie(T_{K'})`, with values in the tangent vectors of the base change
`T_{K'}` as a commutative group scheme. -/
def torusLieExtend (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine T.X.left] :
    GenericLie O T.toGrp →+ GenericLie O' (T' T).toGrp :=
  GenericLie.baseChangeMap O O' K' T.toGrp

/-- Scalar extension of rational points commutes with homomorphisms of
commutative group schemes. -/
theorem torusRationalExtend_groupHom {T U : CommGroupScheme (Spec (CommRingCat.of K))}
    (f : T ⟶ U) (g : rationalPoints T.toGrp) :
    torusRationalExtend F L U (rationalPoints.map (CommGroupScheme.groupHom f) g) =
      rationalPoints.map
        (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (baseMap K K')).map f))
        (torusRationalExtend F L T g) :=
  rationalExtend_groupHom F L f g

/-- Scalar extension of tangent vectors commutes with differentials of
homomorphisms of commutative group schemes. -/
theorem torusLieExtend_groupHom {T U : CommGroupScheme (Spec (CommRingCat.of K))}
    [IsAffine T.X.left] [IsAffine U.X.left] (f : T ⟶ U) (X : GenericLie O T.toGrp) :
    torusLieExtend F L U (GenericLie.map O (CommGroupScheme.groupHom f) X) =
      GenericLie.map O'
        (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (baseMap K K')).map f))
        (torusLieExtend F L T X) :=
  baseChangeMap_groupHom F L f X

section Ramified

variable [FiniteDimensional F L] [ValuativeExtension F L]
  (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)

set_option maxHeartbeats 850000 in
/-- An induced power factorization extends along the coefficient map once the
scalar extension of its induced torus is induced. -/
def WeaklyInducedFactorization.baseChangeOfInduced
    {T : CommGroupScheme (Spec (CommRingCat.of K))} (D : WeaklyInducedFactorization F T)
    (hU' : IsInducedTorus (T' D.induced)) :
    WeaklyInducedFactorization L (T' T) where
  induced := T' D.induced
  isInduced := hU'
  inclusion := (CommGroupScheme.baseChange (baseMap K K')).map D.inclusion
  transfer := (CommGroupScheme.baseChange (baseMap K K')).map D.transfer
  degree := D.degree
  coprime := by
    rw [← MaximalUnramified.inertiaFixedFieldMap_residueChar F L j]
    exact D.coprime
  composite := by
    rw [← Functor.map_comp, D.composite]
    exact TorusSurjectionIsogenySection.baseChange_map_zsmul_id _ _ _

set_option maxHeartbeats 200000 in
include j in
/-- Scalar extension of tangent vectors commutes with the differential of the
inclusion of an induced power factorization and of its base change. -/
theorem WeaklyInducedFactorization.torusLieExtend_baseChangeOfInduced
    (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine T.X.left] [IsAffine (T' T).X.left]
    (D : WeaklyInducedFactorization F T) [IsAffine D.induced.X.left]
    [IsAffine (T' D.induced).X.left] (hU' : IsInducedTorus (T' D.induced))
    [IsAffine (WeaklyInducedFactorization.baseChangeOfInduced F L j D hU').induced.X.left]
    (X : GenericLie O T.toGrp) :
    (torusLieExtend F L D.induced : GenericLie O D.induced.toGrp →+
        GenericLie O' (WeaklyInducedFactorization.baseChangeOfInduced F L j D hU').induced.toGrp)
        (GenericLie.map O (CommGroupScheme.groupHom D.inclusion) X) =
      GenericLie.map O'
        (CommGroupScheme.groupHom
          (WeaklyInducedFactorization.baseChangeOfInduced F L j D hU').inclusion)
        (torusLieExtend F L T X) :=
  torusLieExtend_groupHom F L D.inclusion X

set_option maxHeartbeats 1000000 in
/-- The weakly induced Moy–Prasad comparison commutes with ramified scalar
extension: if `T` has an induced power factorization `D` whose induced torus
stays induced after base change to `K'`, then the depth-`(r, s)` comparison of
`T` over `F` and the depth-`(n, m)` comparison of `T_{K'}` over `L` commute with
`torusRationalExtend` and `torusLieExtend`, for `0 < r ≤ s ≤ 2r`,
`0 < n ≤ m ≤ 2n` and `m ≤ e·s`. -/
theorem moyPrasadWeaklyInducedTorusHom_commutes_torusExtend
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) {e : ℕ}
    (he : IsRamificationIndex F L e) (he₀ : 0 < e)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine T.X.left] [IsAffine (T' T).X.left]
    (hT : IsTorus T.toGrp) (hWeak : IsWeaklyInducedTorus F T)
    (hT' : IsTorus (T' T).toGrp) (hWeak' : IsWeaklyInducedTorus L (T' T))
    (D : WeaklyInducedFactorization F T) [IsAffine D.induced.X.left]
    [IsAffine (T' D.induced).X.left] (hU' : IsInducedTorus (T' D.induced))
    {r s n m : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hn : 0 < n) (hnm : n ≤ m) (hm : m ≤ 2 * n) (hmc : m ≤ (e : ℝ≥0) * s) :
    MoyPrasadHom.Commutes (torusRationalExtend F L T) (torusLieExtend F L T)
      (moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak)
      (moyPrasadWeaklyInducedTorusHom L (T' T) hT' hn hnm hm hWeak') := by
  have hc : (0 : ℝ≥0) < (e : ℝ≥0) := by exact_mod_cast he₀
  have hD₂ : IsAffine
      (WeaklyInducedFactorization.baseChangeOfInduced F L j D hU').induced.X.left :=
    ‹IsAffine (T' D.induced).X.left›
  refine @moyPrasadWeaklyInducedTorusHom_commutes_of_relationTransport F _ _ _ _ L _ _ _ _
    T _ hT hWeak D _ (T' T) _ hT' hWeak'
    (WeaklyInducedFactorization.baseChangeOfInduced F L j D hU')
    hD₂ (e : ℝ≥0) hc (torusRationalExtend F L T) (torusLieExtend F L T)
    (torusRationalExtend F L D.induced) (torusLieExtend F L D.induced)
    (fun g => torusRationalExtend_groupHom F L D.inclusion g)
    ?_
    (fun _ _ _ h => torusMoyPrasadCharacterRelation_ramified F L j hj he he₀ D.induced
      D.isInduced.isTorus h)
    r s n m hr hrs hs hn hnm hm hmc
  intro X
  have h := WeaklyInducedFactorization.torusLieExtend_baseChangeOfInduced F L j T D hU' X
  exact h

end Ramified

end MaximalUnramified

/-- The weakly induced Moy–Prasad comparison of a torus commutes with ramified
scalar extension along the maximal unramified extensions `K → K'` of a finite
extension `L/F` with ramification index `e`, for depths `0 < r ≤ s ≤ 2r`,
`0 < n ≤ m ≤ 2n` and `m ≤ e·s`, provided the torus has an induced power
factorization whose induced torus stays induced over `K'`. -/
def RamifiedTorusMoyPrasadCommutesStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (L : IntermediateField F (SeparableClosure F))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra (inertiaFixedField F) (inertiaFixedField L)]
    [FiniteDimensional F L] [ValuativeExtension F L]
    (j : SeparableClosure F ≃ₐ[L] SeparableClosure L),
    algebraMap (inertiaFixedField F) (inertiaFixedField L) = inertiaFixedFieldMap F L j →
    ∀ {e : ℕ}, IsRamificationIndex F L e → 0 < e →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine T.X.left]
      [IsAffine (CategoryTheory.Functor.obj (CommGroupScheme.baseChange
          (baseMap (inertiaFixedField F) (inertiaFixedField L))) T).X.left]
      (hT : IsTorus T.toGrp) (hWeak : IsWeaklyInducedTorus F T)
      (hT' : IsTorus (CategoryTheory.Functor.obj (CommGroupScheme.baseChange
          (baseMap (inertiaFixedField F) (inertiaFixedField L))) T).toGrp)
      (hWeak' : IsWeaklyInducedTorus L (CategoryTheory.Functor.obj (CommGroupScheme.baseChange
          (baseMap (inertiaFixedField F) (inertiaFixedField L))) T))
      (D : WeaklyInducedFactorization F T) [IsAffine D.induced.X.left]
      [IsAffine (CategoryTheory.Functor.obj (CommGroupScheme.baseChange
          (baseMap (inertiaFixedField F) (inertiaFixedField L))) D.induced).X.left],
      IsInducedTorus (CategoryTheory.Functor.obj (CommGroupScheme.baseChange
          (baseMap (inertiaFixedField F) (inertiaFixedField L))) D.induced) →
      ∀ {r s n m : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
        (hn : 0 < n) (hnm : n ≤ m) (hm : m ≤ 2 * n), m ≤ (e : ℝ≥0) * s →
        MoyPrasadHom.Commutes (MaximalUnramified.torusRationalExtend F L T)
          (MaximalUnramified.torusLieExtend F L T)
          (moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak)
          (moyPrasadWeaklyInducedTorusHom L (CategoryTheory.Functor.obj
              (CommGroupScheme.baseChange (baseMap (inertiaFixedField F) (inertiaFixedField L))) T)
            hT' hn hnm hm hWeak')

set_option maxHeartbeats 3000000 in
/-- Proof of `RamifiedTorusMoyPrasadCommutesStatement` from
`MaximalUnramified.moyPrasadWeaklyInducedTorusHom_commutes_torusExtend`. -/
theorem ramifiedTorusMoyPrasadCommutes : RamifiedTorusMoyPrasadCommutesStatement.{u} :=
  fun F _ _ _ _ L _ _ _ _ _ _ j hj _ he he₀ T _ _ hT hWeak hT' hWeak' D _ _ hU' _ _ _ _
    hr hrs hs hn hnm hm hmc =>
    MaximalUnramified.moyPrasadWeaklyInducedTorusHom_commutes_torusExtend F L j hj he he₀ T
      hT hWeak hT' hWeak' D hU' hr hrs hs hn hnm hm hmc

end Langlands.Geometry.Building
