import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Representation.Geometric.WeylDefinitions
import Langlands.Representation.Jacquet.Coinvariants
import Langlands.Representation.Aubert.General.Parabolic

/-! # Cuspidality and association of cuspidal data for covers of `GL` -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open Geometric (BlockRefinement refinedParabolic)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe uF uV uW

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

section Radical

variable (B : BlockShape r) (S : BlockRefinement B)

/-- The lifted radical `U_{γ,β}` inside the covered Levi of shape `B`, where `γ` is the
flattening of the refinement `S`: the lifted radical of the standard parabolic of shape `γ`,
intersected with the covered Levi of shape `B`. -/
def kpLeviRefinedRadical : Subgroup (leviPreimage B σ) :=
  (@ClosedSemidirect.Triple.U σ.Extension _ D.topology
    (kpParabolicTriple σ D hn (B.flatten S))).subgroupOf (leviPreimage B σ)

theorem mem_kpLeviRefinedRadical (x : leviPreimage B σ) :
    x ∈ kpLeviRefinedRadical σ D hn B S ↔
      (x : σ.Extension) ∈ @ClosedSemidirect.Triple.U σ.Extension _ D.topology
        (kpParabolicTriple σ D hn (B.flatten S)) :=
  Subgroup.mem_subgroupOf

/-- The projection maps the lifted radical onto `U_γ ∩ M_β`. -/
theorem map_projection_kpLeviRefinedRadical :
    ((kpLeviRefinedRadical σ D hn B S).map (leviPreimage B σ).subtype).map (projection σ) =
      (B.flatten S).unipotentSubgroup F ⊓ (B.leviEmbedding F).range := by
  let s := (blockUnipotentSplitting (B.flatten S) n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨u, hu⟩ := (mem_kpLeviRefinedRadical σ D hn B S x).mp hx
    refine ⟨?_, x.property⟩
    change projection σ (x : σ.Extension) ∈ _
    rw [← hu]
    exact (s.property u).symm ▸ u.property
  · rintro g ⟨hg, hgL⟩
    refine ⟨s.val ⟨g, hg⟩, ⟨⟨s.val ⟨g, hg⟩, ?_⟩, ?_, rfl⟩, s.property ⟨g, hg⟩⟩
    · change projection σ (s.val ⟨g, hg⟩) ∈ (B.leviEmbedding F).range
      rw [s.property ⟨g, hg⟩]
      exact hgL
    · exact ⟨⟨g, hg⟩, rfl⟩

end Radical

/-- Quasicuspidality on the covered Levi of shape `B`: the coinvariants of every lifted radical
`U_{γ,β}` attached to a proper refinement vanish. Neither smoothness nor admissibility is part
of this predicate. -/
def IsKPLeviQuasicuspidal (B : BlockShape r) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (leviPreimage B σ) V) : Prop :=
  ∀ S : BlockRefinement B, refinedParabolic F B S ≠ ⊤ →
    Subsingleton (Jacquet.Coinvariants ρ (kpLeviRefinedRadical σ D hn B S))

/-- Quasicuspidality is invariant under an intertwining equivalence. -/
theorem isKPLeviQuasicuspidal_iff_of_equiv (B : BlockShape r) {V : Type uV} {W : Type uW}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (leviPreimage B σ) V} {ρ' : Representation ℂ (leviPreimage B σ) W}
    (e : ρ.Equiv ρ') :
    IsKPLeviQuasicuspidal σ D hn B ρ ↔ IsKPLeviQuasicuspidal σ D hn B ρ' :=
  forall_congr' fun _ => imp_congr_right fun _ => Jacquet.coinvariants_subsingleton_iff e _

/-- Association of cuspidal data on covered standard Levis: a lift `g` of a permutation matrix
conjugates the covered Levi of shape `B` onto that of shape `C`, and the conjugate
`x ↦ ρ(g⁻¹ x g)` of `ρ` is isomorphic to `ρ'`. -/
def KPCuspidalDataAssociated (B C : BlockShape r)
    (ρ : letI := D.topology; SmoothRep.{0, uF, uV} ℂ (leviPreimage B σ))
    (ρ' : letI := D.topology; SmoothRep.{0, uF, uV} ℂ (leviPreimage C σ)) :
    Prop :=
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  ∃ (w : Equiv.Perm (Fin r)) (g : σ.Extension) (_ : projection σ g = permutation r F w)
    (h : ∀ x : σ.Extension, x ∈ leviPreimage C σ ↔ g⁻¹ * x * g ∈ leviPreimage B σ),
    Nonempty ((Aubert.General.conjugationFunctor g h).obj ρ ≅ ρ')

end Langlands.KazhdanPatterson
