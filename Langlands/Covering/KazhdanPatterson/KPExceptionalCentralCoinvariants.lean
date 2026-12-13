import Langlands.Covering.KazhdanPatterson.KPExceptionalImageJacquet
import Langlands.Covering.KazhdanPatterson.RefinedCoverJacquetRepresentation
import Langlands.Covering.KazhdanPatterson.CoverBorelJacquetHom
import Langlands.Covering.KazhdanPatterson.KPPlaceSplitIntertwiners
import Langlands.Covering.KazhdanPatterson.KPCoinvariantWhittakerVanishing

/-! # Central elements of the covered torus modulo the Borel coinvariant relations -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Let `V` be a genuine smooth representation of the cover whose normalized Borel Jacquet module
is isomorphic to the torus representation of the inducing datum `P`. Then every element `z` of
the centre of the covered torus acts on `V` modulo the coinvariant relations of the lifted
unipotent radical `kpBorelRadical` by the scalar `ω(z) δ_B^{1/2}(z)`, where `ω` is the central
character of `P`. -/
theorem sub_mem_relations_kpBorelRadical_of_jacquetIso
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {D : LocalSplitData (projection σ)} (hn : (n : F) ≠ 0)
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    (V : KPGenuineSmoothRep.{u, u} σ D.topology ε) (P : KPPrincipalSeriesCharacter σ D ε)
    (e : (kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).obj V ≅ P.torusRepresentation)
    (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σ))
    (x : letI := D.topology; V.obj) :
    letI := D.topology
    V.obj.representation (z.val : σ.Extension) x -
        ((P.centralCharacter z : ℂ) * (kpBorelHalfModulus D hn z.val : ℂ)) • x ∈
      Jacquet.relations V.obj.representation (kpBorelRadical D hn) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let T₀ := kpParabolicTriple σ D hn (BlockShape.singletons r)
  let e' := (ObjectProperty.ι _).mapIso e
  have hJ := fun a => apply_eq_smul_of_iso e' (fun b => P.torusRepresentation_apply_center z b) a
  have hC := apply_eq_smul_of_equiv
    (kpNormalizedJacquetCoinvariantEquiv (BlockShape.singletons r) σ D hn ε V).symm hJ
  have hmk : (T₀.inverseHalfModulus z.val : ℂ) • Jacquet.mk V.obj.representation T₀.U
      (V.obj.representation (z.val : σ.Extension) x) =
      (P.centralCharacter z : ℂ) • Jacquet.mk V.obj.representation T₀.U x :=
    hC (Jacquet.mk V.obj.representation T₀.U x)
  have hhalf : (T₀.halfModulus z.val : ℂ) * (T₀.inverseHalfModulus z.val : ℂ) = 1 := by
    rw [T₀.inverseHalfModulus_eq_inv]
    exact Units.mul_inv (T₀.halfModulus z.val)
  have hz : Jacquet.mk V.obj.representation T₀.U (V.obj.representation (z.val : σ.Extension) x) =
      ((P.centralCharacter z : ℂ) * (T₀.halfModulus z.val : ℂ)) •
        Jacquet.mk V.obj.representation T₀.U x := by
    have h2 := congrArg (fun w => (T₀.halfModulus z.val : ℂ) • w) hmk
    simp only [smul_smul, hhalf, one_smul] at h2
    rw [h2, mul_comm]
  change _ ∈ Jacquet.relations V.obj.representation T₀.U
  rw [← Jacquet.mk_eq_zero, map_sub, map_smul, hz]
  exact sub_self _

section Whittaker

open Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type u} [Group E] [TopologicalSpace E] [ContinuousMul E] {p : E →* AdelicGL K r}
  {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s) (l : upperUnipotent r (Adeles K) →* E)
  (hc : Continuous l) (hl : IsCompatibleBorelLift U l)
  (hlrat : ∀ x : upperUnipotent r K, l (rationalUpperUnipotent x) = s x.val)
  (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
  (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)

include hc hl hlrat hψ hψK in
/-- Let `V` be as in `sub_mem_relations_kpBorelRadical_of_jacquetIso`, and let `T` be a linear
map from `V` to continuous functions on a cover `E` of `GL_r(𝔸_K)` left invariant under the lift
`s` of the rational points, intertwining `V` with right translation through `j`. For every `z` in
the centre of the covered torus and every `x` there is a finite subset `A` of the lifted unipotent
radical such that, at every point `g` at which right translation by the `j a`, `a ∈ A`, does not
change Whittaker coefficients, the Whittaker coefficient of `T x` satisfies
`W(T x)(g j(z)) = ω(z) δ_B^{1/2}(z) W(T x)(g)`. -/
theorem exists_finset_borelWhittakerCoefficient_mul_center
    {Fv : Type u} [Field Fv] [ValuativeRel Fv] [TopologicalSpace Fv]
    [IsNonarchimedeanLocalField Fv]
    {k n : ℕ} {σ : CentralTwoCocycle (GeneralLinear k Fv) (rootsOfUnity n Fv)}
    {D : LocalSplitData (projection σ)} (hn : (n : Fv) ≠ 0)
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fv)}
    (V : KPGenuineSmoothRep.{u, u} σ D.topology ε) (P : KPPrincipalSeriesCharacter σ D ε)
    (e : (kpNormalizedJacquet σ D hn ε (BlockShape.singletons k)).obj V ≅ P.torusRepresentation)
    (j : σ.Extension →* E) (T : (letI := D.topology; V.obj) →ₗ[ℂ] (E → ℂ))
    (hT : letI := D.topology; ∀ g x,
      T (V.obj.representation g x) = Whittaker.rightTranslation ℂ E (j g) (T x))
    (hTs : ∀ x, T x ∈ continuousRationalInvariantFunctions s)
    (z : Subgroup.center (leviPreimage (BlockShape.singletons k) σ))
    (x : letI := D.topology; V.obj) :
    ∃ A : Finset σ.Extension, (∀ a ∈ A, a ∈ kpBorelRadical D hn) ∧ ∀ g : E,
      (∀ a ∈ A, ∀ φ ∈ continuousRationalInvariantFunctions s,
        borelWhittakerCoefficient U ψ (Whittaker.rightTranslation ℂ E (j a) φ) g =
          borelWhittakerCoefficient U ψ φ g) →
      borelWhittakerCoefficient U ψ (T x) (g * j z.val) =
        ((P.centralCharacter z : ℂ) * (kpBorelHalfModulus D hn z.val : ℂ)) *
          borelWhittakerCoefficient U ψ (T x) g := by
  let : TopologicalSpace σ.Extension := D.topology
  set c : ℂ := (P.centralCharacter z : ℂ) * (kpBorelHalfModulus D hn z.val : ℂ)
  have hrel := sub_mem_relations_kpBorelRadical_of_jacquetIso hn V P e z x
  obtain ⟨A, hAN, hA⟩ := exists_finset_borelWhittakerCoefficient_eq_zero U l hc hl hlrat ψ hψ
    hψK V.obj.representation j T hT hTs (kpBorelRadical D hn) hrel
  refine ⟨A, hAN, fun g hg => ?_⟩
  have h0 := hA g hg
  rw [map_sub, map_smul, hT,
    borelWhittakerCoefficient_sub U l hc hl hlrat ψ hψ hψK
      (rightTranslation_mem_continuousRationalInvariantFunctions (hTs x) _)
      (Submodule.smul_mem _ c (hTs x)),
    borelWhittakerCoefficient_smul U l hc hl hlrat ψ hψ hψK (hTs x), Pi.sub_apply,
    Pi.smul_apply, sub_eq_zero] at h0
  rw [← borelWhittakerCoefficient_mul_right U ψ (T x) (j z.val) g]
  exact h0

end Whittaker

end Langlands.KazhdanPatterson
