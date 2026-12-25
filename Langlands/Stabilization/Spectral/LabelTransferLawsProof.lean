import Langlands.Stabilization.Spectral.LabelTransferLaws
import Langlands.Shimura.LevelHeckeBasis

/-! # Fixed-place pullback and passage to almost-everywhere classes -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Global Langlands.Shimura.LevelHecke

namespace Langlands.Stabilization.Spectral

variable {F : Type} [Field F] [NumberField F]
  {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine J.X.left]

section Infinite

variable [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
  {E : AdelicTwist F J} {D : AdelicTwist F G}

theorem InfinitesimalRestriction.existsUnique_iff (R : InfinitesimalRestriction E D)
    (ν' : CanonicalInfinitesimalCharacter F J E.smooth) :
    (∃! ν, R.Related ν' ν) ↔ ∃ ψ : R.Q →ₐ[ℂ] ℂ, ν' = ψ.comp R.specialize := by
  constructor
  · rintro ⟨_, ⟨ψ, h, _⟩, _⟩
    exact ⟨ψ, h⟩
  · rintro ⟨ψ, rfl⟩
    refine ⟨ψ.comp R.pull, ⟨ψ, rfl, rfl⟩, ?_⟩
    rintro ν ⟨φ, h, rfl⟩
    have e : ψ = φ := by
      apply AlgHom.ext
      intro q
      obtain ⟨z, rfl⟩ := R.onto q
      exact DFunLike.congr_fun h z
    rw [e]

end Infinite

variable {K : AdelicLevels F G} {K' : AdelicLevels F J}
  {V : Finset (FinitePlace F)} {U : HeckeSpectrum F G} {U' : HeckeSpectrum F J}
  {H : HeckeData F G} {H' : HeckeData F J} {T : HeckeTransfer U' H' U H}
  {c d : K.Character V} {c' : K'.Character V}

theorem SphericalTransfer.pullback (h : SphericalTransfer T c' c)
    (v : FinitePlace F) (hv : v ∉ V) (hb : v ∉ T.bad) (g : PlaceGroupPoints F G (.inr v)) :
    AdelicLevels.localValue c v g =
      (T.pull v hb g).sum fun x b => b * AdelicLevels.localValue c' v x := by
  obtain ⟨p', p, hc', hc, _, hm⟩ := h
  have he : AdelicLevels.localValue c' v = U'.eval v (p'.value v hv) := funext (hc'.single v hv)
  rw [hc.single v hv, he]
  exact T.satake v hb _ _ (hm v hv hb) g

/-- A character with a product realization is determined by the single-place values. -/
theorem AdelicLevels.Realizes.ext_char {p q : U.Family V}
    (hc : AdelicLevels.Realizes c p) (hd : AdelicLevels.Realizes d q)
    (h : ∀ v, v ∉ V → AdelicLevels.localValue c v = AdelicLevels.localValue d v) : c = d := by
  have he (v : FinitePlace F) (hv : v ∉ V) : U.eval v (p.value v hv) = U.eval v (q.value v hv) :=
    (funext (hc.single v hv)).symm.trans ((h v hv).trans (funext (hd.single v hv)))
  apply AlgHom.ext
  intro x
  have hx : x ∈ Submodule.span ℂ (Set.range fun g =>
      (doubleCoset (K.away V) g : Langlands.Shimura.LevelHecke.LevelHeckeAlgebra ℂ
        (K.away V).subgroup)) := by
    rw [span_doubleCoset]
    exact Submodule.mem_top
  refine LinearMap.eqOn_span (f := c.toLinearMap) (g := d.toLinearMap) ?_ hx
  rintro _ ⟨g, rfl⟩
  change c (doubleCoset (K.away V) g) = d (doubleCoset (K.away V) g)
  rw [hc.product g, hd.product g]
  exact congrArg finprod (funext fun v => congrFun (he v.val v.property) _)

theorem SphericalTransfer.unique (h : SphericalTransfer T c' c)
    (k : SphericalTransfer T c' d) : c = d := by
  have pull := h.pullback
  have pull' := k.pullback
  obtain ⟨_, _, _, hc, hbad, _⟩ := h
  obtain ⟨_, _, _, hd, _⟩ := k
  apply hc.ext_char hd
  intro v hv
  have hb : v ∉ T.bad := fun h => hv (hbad h)
  exact funext fun g => (pull v hv hb g).trans (pull' v hv hb g).symm

theorem MatchesOutside.restrict {p' : U'.Family V} {p : U.Family V} (h : MatchesOutside T p' p)
    (W : Finset (FinitePlace F)) (i : V ⊆ W) : MatchesOutside T (p'.restrict i) (p.restrict i) :=
  ⟨h.1.trans i, fun v hv hb => h.2 v (fun e => hv (i e)) hb⟩

theorem MatchesOutside.transfer_class {p' : U'.Family V} {p : U.Family V}
    (h : MatchesOutside T p' p) (a' : U'.CA H') (a : U.CA H)
    (ha' : p'.toClass = a'.val) (ha : p.toClass = a.val) : T.transfer.val a' = a := by
  apply (T.transfer.property a' a).2
  exact ⟨V, V, p', p, ha', ha, Eventually.of_forall fun v hb hv _ => h.2 v hv hb⟩

theorem labelTransferLaws : LabelTransferLawsStatement := by
  intro F _ _ G J _ _
  refine ⟨?_, ?_⟩
  · intro _ _ E D R ν'
    exact R.existsUnique_iff ν'
  intro K K' V U U' H H' T
  exact ⟨fun _ _ h => ⟨fun _ => h.unique, h.pullback⟩,
    fun _ _ h => ⟨h.restrict, h.transfer_class⟩⟩

end Langlands.Stabilization.Spectral
