import Langlands.Representation.RealReductive.VoganCuspidalLift
import Langlands.Representation.RealReductive.VoganUnitaryStageConstruction

/-! # The derived presentation attached to cuspidal data -/

noncomputable section
namespace Langlands.RealReductive.VoganCharacterData
open scoped TensorProduct
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {γ : VoganCharacterData R}

private def modelOn (M : RealReductiveGroup 𝔸 G) (π : FrechetRepresentation.{v,w} G)
    (X : ModuleRep.{v,u,z} M.harishChandraPair) (E : Submodule ℂ π.Space) : Prop :=
  ∃ (ρ : Representation ℂ M.maximalCompact E)
    (d : M.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E)
    (h : (∀ (k : M.maximalCompact) (x : E), (ρ k x : π.Space) = π.action (k : G) x) ∧
      (∀ (Y : M.lieAlgebra) (x : E), (d ((1 : ℂ) ⊗ₜ[ℝ] Y) x : π.Space) =
        lieDerivativeFrechet M π Y x) ∧ M.IsGKModule ρ d),
    X.IsEquivalent ⟨E,ρ,d,h.2.2⟩

set_option maxHeartbeats 1600000 in
/-- A compact factor model can be re-expressed in a second realization with
the same ambient embedding and involution, regardless of its hull equations. -/
theorem IsCompactFactorStandardModule.change_realization {S : Subgroup G}
    {M : RealReductiveSubgroup R S} (M' : RealReductiveSubgroup R S)
    {π : FrechetRepresentation.{v,w} S} {X : ModuleRep.{v,u,z} M.group.harishChandraPair}
    (h : γ.IsCompactFactorStandardModule M X) (hx : M.group.IsHarishChandraModel π X) :
    ∃ X' : ModuleRep.{v,u,z} M'.group.harishChandraPair,
      M'.group.IsHarishChandraModel π X' ∧ γ.IsCompactFactorStandardModule M' X' := by
  obtain ⟨⟨d,hd,f,hf,eqs,heqs,H,hH,h₁,h₂,h₃,h₄⟩,ef,ed,hl⟩ := M
  obtain ⟨⟨d',hd',f',hf',eqs',heqs',H',hH',h₁',h₂',h₃',h₄'⟩,ef',ed',hl'⟩ := M'
  change d = R.dagger at ed
  change d' = R.dagger at ed'
  change f = R.toUnits.comp S.subtype at ef
  change f' = R.toUnits.comp S.subtype at ef'
  subst d d' f f'
  let m : RealReductiveGroup 𝔸 S :=
    ⟨R.dagger,hd,R.toUnits.comp S.subtype,hf,eqs,heqs,H,hH,h₁,h₂,h₃,h₄⟩
  let m' : RealReductiveGroup 𝔸 S :=
    ⟨R.dagger,hd',R.toUnits.comp S.subtype,hf',eqs',heqs',H',hH',h₁',h₂',h₃',h₄'⟩
  have hit : iteratedLieDerivativeFrechet m π = iteratedLieDerivativeFrechet m' π := by
    funext l x
    induction l with
    | nil => rfl
    | cons y l ih =>
      rw [iteratedLieDerivativeFrechet_cons, ih]
      rfl
  have he : harishChandraSpace m π = harishChandraSpace m' π := by
    have hs : smoothVectorsFrechet m π = smoothVectorsFrechet m' π := by
      apply Submodule.ext
      intro x
      simp only [smoothVectorsFrechet, Submodule.mem_mk, AddSubmonoid.mem_mk, hit]
      rfl
    rw [harishChandraSpace, harishChandraSpace, hs]
    rfl
  change modelOn m π X (harishChandraSpace m π) at hx
  rw [he] at hx
  obtain ⟨C,j,τ,Q,hc,ht,hj,hτ,hq⟩ := h
  refine ⟨X,hx,⟨C.lie,C.thetaStable,C.commute⟩,j,τ,
    ⟨Q.lie,Q.thetaStable,⟨Q.levi.group,Q.levi.toUnits_eq,Q.levi.dagger_eq,Q.levi.lie_le⟩,
      Q.leviInLie,Q.projection,Q.projectionOnLevi,Q.projectionAd,Q.compactGrading⟩,
    hc,ht,hj,hτ,?_⟩
  exact hq

variable (γ : VoganCharacterData R) (P : ParabolicPair R)

/-- Compact Cartan and inducing line of the cuspidal construction, expressed
in the canonical zero Levi. The parameter `w` controls the carrier of the line. -/
structure CuspidalPresentation where
  cartan : VoganCartan P.zeroLevi
  inclusion : cartan.complexLie →ₗ[ℂ] γ.cartan.complexLie
  character : cartan.compactSubgroup →* ℂˣ
  borel : VoganThetaParabolic P.zeroLevi
  compactLie : cartan.lie.toSubmodule.map P.zeroLeviRealization.lieInclusion.toLinearMap =
    γ.cartan.compactLie
  compactGroup : cartan.compactSubgroup.map P.zeroLeviSubgroup.subtype = γ.cartan.compactSubgroup
  inclusion_eq : ∀ H, (inclusion H : R.complexLieAlgebra) = P.zeroLeviRealization.complexInclusion (H : P.zeroLevi.complexLieAlgebra)
  character_eq : ∀ (t : cartan.compactSubgroup) (t' : γ.cartan.compactSubgroup),
    (t.1 : G) = (t' : G) → character t = γ.compactCharacter t'
  compact : cartan.lie.toSubmodule ≤ P.zeroLevi.realKAlgebra.toSubmodule
  geometry : borel.HasRootGeometry cartan (γ.weight.comp inclusion)
  range_eq : LinearMap.range borel.levi.complexInclusion.toLinearMap = cartan.complexLie
  normalizer : P.zeroLevi.complexLieNormalizer borel.lie = cartan.compactSubgroup
  regular : ∀ α, cartan.IsRoot α → ∀ H, cartan.IsCoroot α H →
    (cartan.compactWeight (γ.weight.comp inclusion) H).re ≠ 0
  twist : cartan.compactSubgroup →* ℂˣ
  line : ModuleRep.{v,u,max u v w} borel.levi.group.harishChandraPair
  coord : line.Space ≃ₗ[ℂ] ℂ
  twisted : borel.HasCompactCharacter cartan (γ.weight.comp inclusion) character twist
  action : ∀ (k : borel.levi.group.maximalCompact) (t : cartan.compactSubgroup),
    (k.1 : P.zeroLeviSubgroup) = (t : P.zeroLeviSubgroup) →
    ∀ x, coord (line.groupAction k x) = (twist t : ℂ) * coord x
  differential : ∀ (Y : borel.levi.group.complexLieAlgebra) (H : cartan.complexLie),
    borel.levi.complexInclusion Y = (H : P.zeroLevi.complexLieAlgebra) →
    ∀ x, coord (line.lieAction Y x) =
      (γ.weight.comp inclusion - cartan.rhoParabolic (γ.weight.comp inclusion)) H * coord x

variable {γ P} {ν : P.ComplexDual} {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}

theorem HasCuspidalData.exists_canonical_model (h : γ.HasCuspidalData P σ ν) :
    ∃ X : ModuleRep.{v,u,max u v w} P.zeroLevi.harishChandraPair,
      P.zeroLevi.IsHarishChandraModel σ.toFrechet X ∧
      γ.IsCompactFactorStandardModule P.zeroLeviRealization X := by
  obtain ⟨_,_,_,_,_,_,M,X,_,hx,hX⟩ := h
  exact hX.change_realization P.zeroLeviRealization hx

/-- The cuspidal data specify a derived value for normalized real induction,
with the compact Cartan and all character identifications retained. -/
theorem HasCuspidalData.exists_presentation (h : γ.HasCuspidalData P σ ν)
    (ha : IsAdmissibleLC σ.action P.zeroLevi.maximalCompact) :
    ∃ D : CuspidalPresentation.{u,v,w} γ P,
      IsDerivedRightAdjointValue (P.cuspidalMap D.borel) D.borel.degree
        (P.cuspidalInput ν D.borel D.line) (hilbertPairModule R (P.normalizedInduction σ ν)) := by
  obtain ⟨X,hx,C,j,τ,Q,hc,ht,hj,hτ,hk,hg,hr,hn,hreg,δ,W,e,hd,haction,hdiff,hs⟩ :=
    h.exists_canonical_model
  exact ⟨⟨C,j,τ,Q,hc,ht,hj,hτ,hk,hg,hr,hn,hreg,δ,W,e,hd,haction,hdiff⟩,
    P.cuspidal_derived_of_model ν Q σ ha hx hs⟩

end Langlands.RealReductive.VoganCharacterData
