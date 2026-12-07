import Langlands.Covering.CentralCoverAutomorphicForms
import Langlands.Global.AdelicIntertwiningOperator

/-! # Eisenstein series and intertwining operators on finite central coverings

Bernstein–Lapid §2.2 transported to a covering `π : E → G(𝔸)` with a lift `σ` of `G(F)`
(Mœglin–Waldspurger I.1.3, II.1.5, II.1.6): for a function `φ` on `E` and
`λ ∈ X^*(P) ⊗ ℂ`, `φ_λ(e) = φ(e) m_P(π e)^λ`, the Eisenstein series is
`E(e, φ, λ) = ∑_{γ ∈ P(F) \ G(F)} φ_λ(σ(γ) e)`, and the intertwining operator is
`M(w, λ)φ (e) = m_Q(π e)^{-wλ} ∫_{(V(F) ∩ wU(𝔸)w⁻¹) \ V(𝔸)} φ_λ(σ(w)⁻¹ ι_V(v) e) dv`
for a lift `ι_V` of `V(𝔸)`. The parabolic subgroup `ι_U(U(𝔸)) σ(M(F))` of `E` is the
subgroup under which the inducing functions are left invariant. -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint innerAdelicPoint_eq_rational)

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  {E : Type v} [Group E]

/-- The twist `φ_λ(e) = φ(e) m_P(π e)^λ` of a function `φ` on the covering. -/
def parameterTwist (hK : IsIwasawaCompact p K) (π : E →* AdelicGroupPoints F G) (φ : E → ℂ)
    (lam : ComplexCharacterParameter F P) (e : E) : ℂ :=
  φ e * hK.heightPower lam (π e)

/-- The Eisenstein series `E(e, φ, λ) = ∑_{γ ∈ P(F) \ G(F)} φ_λ(σ(γ) e)` on the covering,
with the chosen representative `γ ∈ G(F)` of each coset, as the unconditional sum of the
terms; it is `0` where the terms are not summable. -/
def eisensteinSeries (hK : IsIwasawaCompact p K) (π : E →* AdelicGroupPoints F G)
    (σ : rationalSubgroup F G →* E) (φ : E → ℂ) (lam : ComplexCharacterParameter F P)
    (e : E) : ℂ :=
  ∑' c : ParabolicRationalCosets F p, parameterTwist hK π φ lam (σ (Quotient.out c) * e)

variable {U M : GroupScheme (Spec (CommRingCat.of F))}

/-- The subgroup `ι_U(U(𝔸)) σ(M(F))` of the covering, for a lift `ι_U` of the adelic points
of the unipotent radical `iU : U → P` and the Levi subgroup `l : M → P`. -/
def parabolicCoverSubgroup (σ : rationalSubgroup F G →* E) (iU : U ⟶ P) (l : M ⟶ P)
    (jU : parabolicUnipotentImage F p iU →* E) : Subgroup E :=
  jU.range ⊔ ((parabolicLeviRationalImage F p l).subgroupOf (rationalSubgroup F G)).map σ

omit [IsAffine G.X.left] [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- The rational Levi points `M(F)` lie in the rational points `G(F)`. -/
theorem parabolicLeviRationalImage_le_rationalSubgroup (l : M ⟶ P) :
    parabolicLeviRationalImage F p l ≤ rationalSubgroup F G := by
  rintro x ⟨m, rfl⟩
  exact ⟨M.affinePointsTarget (l ≫ p) (CommAlgCat.of F F) m,
    DFunLike.congr_fun (rational_naturality F M (l ≫ p)) m⟩

omit [IsAffine G.X.left] [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- For the identity covering with the subtype lifts, the parabolic subgroup of the covering
is `U(𝔸) M(F)`. -/
theorem parabolicCoverSubgroup_subtype (iU : U ⟶ P) (l : M ⟶ P) :
    parabolicCoverSubgroup (rationalSubgroup F G).subtype iU l
        (parabolicUnipotentImage F p iU).subtype =
      parabolicQuotientSubgroup F p iU l := by
  rw [parabolicCoverSubgroup, Subgroup.range_subtype, Subgroup.subgroupOf_map_subtype,
    inf_of_le_left (parabolicLeviRationalImage_le_rationalSubgroup l)]
  rfl

omit [IsAffine G.X.left] [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- For the identity covering with the subtype lift of `G(F)`, the Eisenstein series is the
linear one. -/
theorem eisensteinSeries_id (hK : IsIwasawaCompact p K) (φ : AdelicGroupPoints F G → ℂ)
    (lam : ComplexCharacterParameter F P) :
    eisensteinSeries hK (MonoidHom.id _) (rationalSubgroup F G).subtype φ lam =
      hK.eisensteinSeries φ lam :=
  rfl

variable (F G) in
/-- The point `w ∈ G(F)` of a point over the base, as an element of the rational
subgroup of `G(𝔸)`. -/
def rationalInnerPoint (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) :
    rationalSubgroup F G :=
  ⟨innerAdelicPoint F G w, _, (innerAdelicPoint_eq_rational F G w).symm⟩

section Operator

variable [LocallyOfFiniteType G.X.hom] {V Q M' : GroupScheme (Spec (CommRingCat.of F))}

variable (F) in
/-- The adelic points of `V`, as points of `G` through `iV ≫ q`, lie in the image of `V(𝔸)`
under `iV ≫ q`. -/
theorem adelicPoints_range_le_parabolicUnipotentImage {G : GroupScheme (Spec (CommRingCat.of F))}
    (q : Q ⟶ G) (iV : V ⟶ Q) :
    AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) ≤
      parabolicUnipotentImage F q iV := by
  rintro x ⟨y, hy⟩
  exact ⟨y, hy⟩

/-- The integrand `v ↦ φ_λ(σ(w)⁻¹ ι_V(v) e)` of the intertwining integral on the covering,
evaluated at the chosen representative `v ∈ V(𝔸)` of each class in
`(V(F) ∩ wU(𝔸)w⁻¹) \ V(𝔸)`, for a lift `ι_V` of `V(𝔸)`. -/
def intertwiningIntegrand (hK : IsIwasawaCompact p K) (π : E →* AdelicGroupPoints F G)
    (σ : rationalSubgroup F G →* E) (iU : U ⟶ P) (j : V ⟶ G)
    (jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E)
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (φ : E → ℂ)
    (lam : ComplexCharacterParameter F P) (e : E)
    (x : LeftCosetSpace (intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w))) : ℂ :=
  parameterTwist hK π φ lam ((σ (rationalInnerPoint F G w))⁻¹ * jV (Quotient.out x) * e)

/-- The intertwining integral `∫_{(V(F) ∩ wU(𝔸)w⁻¹) \ V(𝔸)} φ_λ(σ(w)⁻¹ ι_V(v) e) dv` on the
covering, for the Haar measure on `V(𝔸)` with `vol(V(F) \ V(𝔸)) = 1`; it is `0` where the
integrand is not integrable. -/
def intertwiningIntegral (hK : IsIwasawaCompact p K) (π : E →* AdelicGroupPoints F G)
    (σ : rationalSubgroup F G →* E) (iU : U ⟶ P) (j : V ⟶ G) [IsAffine V.X.left]
    [IsClosedImmersion j.hom.hom.left]
    (jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E)
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (φ : E → ℂ)
    (lam : ComplexCharacterParameter F P) (e : E) : ℂ :=
  ∫ x, intertwiningIntegrand hK π σ iU j jV w φ lam e x
    ∂intertwiningMeasure F p iU j (innerAdelicPoint F G w)

/-- The intertwining operator `M(w, λ)φ (e) = m_Q(π e)^{-wλ} ∫ φ_λ(σ(w)⁻¹ ι_V(v) e) dv` on the
covering, for the unipotent radical `iV : V → Q` of `Q`, a lift `ι_V` of its adelic points
`V(𝔸)` and the parameter `wλ = weylParameter l c π' λ`. -/
def intertwiningOperator [IsAffine Q.X.left] {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left]
    (hK : IsIwasawaCompact p K) (hK' : IsIwasawaCompact q K) (π : E →* AdelicGroupPoints F G)
    (σ : rationalSubgroup F G →* E) (iU : U ⟶ P) (l : M ⟶ P) (iV : V ⟶ Q) [IsAffine V.X.left]
    [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (jV : parabolicUnipotentImage F q iV →* E)
    (c : M' ⟶ M) (π' : Q ⟶ M') (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (φ : E → ℂ) (lam : ComplexCharacterParameter F P) (e : E) : ℂ :=
  hK'.heightPower (-weylParameter l c π' lam) (π e) *
    intertwiningIntegral hK π σ iU (iV ≫ q)
      (jV.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV)))
      w φ lam e

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- For the identity covering with the subtype lifts, the intertwining operator is the
linear one. -/
theorem intertwiningOperator_id [IsAffine Q.X.left] {q : Q ⟶ G}
    [IsClosedImmersion q.hom.hom.left] (hK : IsIwasawaCompact p K) (hK' : IsIwasawaCompact q K)
    (iU : U ⟶ P) (l : M ⟶ P) (iV : V ⟶ Q) [IsAffine V.X.left]
    [IsClosedImmersion (iV ≫ q).hom.hom.left] (c : M' ⟶ M) (π' : Q ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (φ : AdelicGroupPoints F G → ℂ)
    (lam : ComplexCharacterParameter F P) :
    intertwiningOperator hK hK' (MonoidHom.id _) (rationalSubgroup F G).subtype iU l iV
        (parabolicUnipotentImage F q iV).subtype c π' w φ lam =
      hK.intertwiningOperator hK' iU l iV c π' w φ lam :=
  rfl

end Operator

end Langlands.Covering.CentralCover
