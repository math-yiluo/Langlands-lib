import Langlands.Stabilization.Local.CompactPhi
import Langlands.Stabilization.Local.CompactCharacterProof

/-! # Construction by the twisted Paley–Wiener theorem

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.3(ii), proof on p. 941, with the level control used on p. 944 in the
proof of VIII.1.4(6). The compact values of a test at a fixed level are
confined to finitely many inducing families, are trigonometric polynomials and
respect the Weyl identifications; Paley–Wiener realizes them at one level. -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.CompactSpectrum
open HarmonicAnalysis HarishChandraSchwartz Chamber Chamber.InducingFamily

universe u v w t r s

variable {M : Type u} [Group M] [TopologicalSpace M]
    {B : Type v} [AddCommGroup B] {D : HeightChart M B} {ι : Type w}
    {O : OrbitalChart D ι} {G : Type t} [Group G] [TopologicalSpace G]
    {I : Type s} {S : CompactSpectrum.{u,v,w,t,r,s} O G I}

/-- Under `Matches`, the compact values satisfy the scalar relation recorded by
each Weyl identification. -/
theorem Matches.compatible (h : S.Matches) (f : SchwartzBruhat G)
    (i j : I) (μ : (S.family i).Parameter) (ν : (S.family j).Parameter) (c : ℂ)
    (hc : S.weyl i j μ ν c) :
    (S.family i).compactJ f μ = c * (S.family j).compactJ f ν := by
  obtain ⟨A, hA⟩ := (compactCharacter (S.family j)).1
  rw [(h i j μ ν c hc).equal f]
  change (S.family j).compactJ (c • f) ν = _
  rw [← hA, ← hA, map_smul, Pi.smul_apply, smul_eq_mul]

/-- For each input level there is one output level at which every test of the
input level has a representative with the prescribed traces. -/
private theorem representatives (hm : S.Matches) (hf : S.FiniteAtLevel) (hp : S.PaleyWiener)
    (K : CompactOpenSubgroup G) :
    ∃ L : CompactOpenSubgroup M, ∀ f : SchwartzBruhat G, IsBiInvariant K.toSubgroup f →
      ∃ φ : SchwartzBruhat M, IsBiInvariant L.toSubgroup φ ∧
        ∀ i μ, S.trace i μ (O.compact.classOf φ) = (S.family i).compactJ f μ := by
  obtain ⟨F,hF⟩ := hf K
  obtain ⟨L,hL⟩ := hp.2 F
  refine ⟨L, fun f hK => hL (fun i => (S.family i).compactJ f) ?_ ?_ (hm.compatible f)⟩
  · exact fun i hi => (compactCharacter (S.family i)).2.2.2.1 f (hF f hK i hi)
  · exact fun i => (compactCharacter (S.family i)).2.1 f

/-- Separation of orbital classes by the traces gives uniqueness of a map
satisfying the trace identity. -/
theorem Represents.unique (hs : S.Separates) {T U : SchwartzBruhat G →ₗ[ℂ] O.compact.Q}
    (hT : S.Represents T) (hU : S.Represents U) : T = U := by
  apply LinearMap.ext
  exact fun f => hs _ _ fun i μ => (hT f i μ).trans (hU f i μ).symm

/-- The selected map satisfies the trace identity. -/
theorem compactPhi_spec (h : ∃! T, S.Represents T) : S.Represents (S.compactPhi h) :=
  h.exists.choose_spec

/-- Proof of `CompactPhiStatement`. -/
theorem compactPhiConstruction : CompactPhiStatement.{u,v,w,t,r,s} := by
  intro M _ _ B _ D ι O G _ _ _ _ _ _ I S hm hf hp
  have reps := representatives hm hf hp
  refine ⟨?_, ?_, compactPhi_spec⟩
  · have existsClass (f : SchwartzBruhat G) :
        ∃ q : O.compact.Q, ∀ i μ, S.trace i μ q = (S.family i).compactJ f μ := by
      obtain ⟨K, -, hc, hk⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {f} ⊤
      have hb := hk f (by simp)
      have hK : IsBiInvariant K.toSubgroup f := fun k h l h' g =>
        (hb.2 ⟨l,h'⟩ _).trans (hb.1 ⟨k,h⟩ _)
      obtain ⟨_, hL⟩ := reps ⟨K,hc⟩
      obtain ⟨φ,_,hφ⟩ := hL f hK
      exact ⟨O.compact.classOf φ, hφ⟩
    choose T hT using existsClass
    let U : SchwartzBruhat G →ₗ[ℂ] O.compact.Q :=
      { toFun := T
        map_add' := by
          intro f g
          apply hp.1
          intro i μ
          obtain ⟨A,hA⟩ := (compactCharacter (S.family i)).1
          rw [map_add, hT, hT, hT, ← hA, ← hA, ← hA, map_add, Pi.add_apply]
        map_smul' := by
          intro c f
          apply hp.1
          intro i μ
          obtain ⟨A,hA⟩ := (compactCharacter (S.family i)).1
          simp only [RingHom.id_apply, map_smul, hT, ← hA, Pi.smul_apply] }
    have hU : S.Represents U := hT
    exact ⟨U,hU,fun _ h => Represents.unique hp.1 h hU⟩
  · intro T hT K
    obtain ⟨L,hL⟩ := reps K
    refine ⟨L, fun f hK => ?_⟩
    obtain ⟨φ,hφ,he⟩ := hL f hK
    exact ⟨φ,hφ,hp.1 _ _ fun i μ => (he i μ).trans (hT f i μ).symm⟩

end Langlands.Stabilization.Local.CompactSpectrum
