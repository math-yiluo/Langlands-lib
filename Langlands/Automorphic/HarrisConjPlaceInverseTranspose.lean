import Langlands.Automorphic.HarrisSquareIntegrableConjPlaceProof
import Langlands.Automorphic.FiniteAdelicTransposePairing

/-!
# Local components at conjugate places as inverse-transpose twists

Let `E` be a CM field with complex conjugation `c` and compact adele quotient
(`CompactSpace (AdeleQuotient E)`), `π` a conjugate self-dual cuspidal realization of `GL_{r+1}`
over `E` with a spectral presentation `P`, and `p` a finite place with conjugate place
`q = c(p)`. Assume that the local components `π_p` and `π_q` of `P` are irreducible and that
`π_q` is admissible. The published lemma `exists_conjPlace_localInvariantPairing` chooses an
operator `a` of the automorphic operator algebra commuting with the local group at `p`, applies
it to the lift of `π_p` into the realization, and evaluates the conjugate contragredient pairing
of `π` on this transformed lift and the lift of `π_q`. The result is a nonzero pairing between
`π_p` and `π_q`, invariant when `GL_{r+1}(E_q)` acts on `π_p` through the entrywise completion
isomorphism `α : GL_{r+1}(E_q) ≃ GL_{r+1}(E_p)`. Irreducibility of `π_p ∘ α` and of `π_q` makes
it nondegenerate on both sides; it then identifies `π_p ∘ α` with the smooth dual of `π_q`, and
the Gelfand–Kazhdan theorem identifies that smooth dual with `π_q ∘ ι`, `ι` the inverse
transpose. Hence `π_p ∘ α ≅ π_q ∘ ι`.
-/

noncomputable section

universe u uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open NumberField Langlands.Automorphic Langlands.Global.CMConjugation
open Langlands.Global.AdelicFunctoriality (finitePlaceEquiv finiteCompletionEquiv)
open Langlands.Global.CompletionPadic

/-- A nondegenerate invariant pairing between an irreducible admissible representation `ρ` and
a smooth representation `σ` of `GL_{r+1}(E_q)` identifies `σ` with `ρ` composed with the inverse
transpose: the pairing identifies `σ` with the smooth dual of `ρ`, and the Gelfand–Kazhdan
theorem identifies the smooth dual of `ρ` with `ρ ∘ ι`. -/
theorem nonempty_equiv_inverseTranspose_of_pairing {E : Type u} [Field E] [NumberField E]
    (q : FinitePlace E) (r : ℕ)
    {V W : Type uV} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (FiniteLocalGL E (r + 1) q) V)
    (σ : Representation ℂ (FiniteLocalGL E (r + 1) q) W)
    (hρA : Langlands.IsAdmissible ρ) (hρI : ρ.IsIrreducible) (hσS : Langlands.IsSmooth σ)
    (b : W →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hinv : ∀ g w v, b (σ g w) (ρ g v) = b w v)
    (hleft : ∀ w : W, (∀ v : V, b w v = 0) → w = 0)
    (hright : ∀ v : V, (∀ w : W, b w v = 0) → v = 0) :
    Nonempty (Representation.Equiv σ
      (ρ.comp (GeneralLinear.inverseTranspose (r + 1) (FiniteCompletion E q)).toMonoidHom)) := by
  have hσSc : @Langlands.IsSmooth ℂ (FiniteLocalGL E (r + 1) q) W _ _ _ _
      ((padicField q).canonicalGeneralLinearTopology (r + 1)) σ := by
    rw [← FiniteAdelicGL.localGL_topology_eq E q (r + 1)]
    exact hσS
  have hρAc : @Langlands.IsAdmissible ℂ (FiniteLocalGL E (r + 1) q) V _ _ _ _
      ((padicField q).canonicalGeneralLinearTopology (r + 1)) ρ := by
    rw [← FiniteAdelicGL.localGL_topology_eq E q (r + 1)]
    exact hρA
  let T := (padicField q).canonicalTopologicalData
  let := T.topology
  let _ : TopologicalSpace (Langlands.GeneralLinear (r + 1) (padicField q).Carrier) :=
    (padicField q).canonicalGeneralLinearTopology (r + 1)
  let _ : IsTopologicalGroup (Langlands.GeneralLinear (r + 1) (padicField q).Carrier) :=
    (padicField q).canonicalGeneralLinearTopologicalGroup (r + 1)
  obtain ⟨Φ, -⟩ := smoothInvariantPairingDuality
    (GeneralLinear.compactOpen_cofinal (padicField q) T (r + 1)) ρ σ hρAc hσSc b hinv hleft hright
  obtain ⟨Eg, hEg⟩ := gelfandKazhdanContragredient (residuePrime q) inferInstance
    (padicField q) r V ρ hρAc hρI
  exact ⟨Φ.trans (Representation.Equiv.mk Eg fun g => LinearMap.ext fun x => hEg g x).symm⟩

variable {E : Type u} [Field E] [NumberField E] [IsCMField E]

private local instance (n : ℕ) : AddCommGroup (RationalInvariantFunctions E n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (ContinuousRationalFunctions E n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions E n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (AutomorphicForms E n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (StableAutomorphicFunctions E n) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} (S : OperatorRealization E n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _
private local instance {n : ℕ} {v : FinitePlace E} (S : LocalRealization E n v) :
    AddCommGroup S.Space :=
  Submodule.addCommGroup _

variable [CompactSpace (AdeleQuotient E)]

set_option maxHeartbeats 1000000 in
/-- **Local components at conjugate places.** For a spectral presentation of a conjugate
self-dual cuspidal realization, with irreducible components at `p` and at `q = c(p)` and an
admissible component at `q`, `π_p ∘ α ≅ π_q ∘ ι`, where `α : GL_{r+1}(E_q) ≃ GL_{r+1}(E_p)` is
the entrywise completion isomorphism and `ι` is the inverse transpose. -/
theorem nonempty_equiv_localComponent_conjPlace {r : ℕ} (S : CuspidalOperatorRealization E r)
    (P : CuspidalSpectralPresentation.{u, uV} S) (hS : S.isoClass.IsConjugateSelfDual)
    (p : FinitePlace E) (hIp : (P.localComponent p).IsIrreducible)
    (hIq : (P.localComponent (finitePlaceEquiv (fieldConj E) p)).IsIrreducible)
    (hAq : (P.localComponent (finitePlaceEquiv (fieldConj E) p)).IsAdmissible) :
    Nonempty (Representation.Equiv
      ((P.localComponent p).representation.comp
        (AdelicGLTransport.localEquiv (r + 1) (fieldConj E) p).toMonoidHom)
      ((P.localComponent (finitePlaceEquiv (fieldConj E) p)).representation.comp
        (GeneralLinear.inverseTranspose (r + 1)
          (FiniteCompletion E (finitePlaceEquiv (fieldConj E) p))).toMonoidHom)) := by
  obtain ⟨B, hBinv, -, hBinj, -⟩ := (S.isoClass_isConjugateSelfDual_iff).mp hS
  have hW : (P.localComponent p).toSubmodule ≤
      S.realization.toFiniteRealization.toSubmodule := fun f hf =>
    P.finiteSlice.le_image (P.presentation.localComponent_le P.finiteSlice.nonzero p hf)
  have hW' : (P.localComponent (finitePlaceEquiv (fieldConj E) p)).toSubmodule ≤
      S.realization.toFiniteRealization.toSubmodule := fun f hf =>
    P.finiteSlice.le_image (P.presentation.localComponent_le P.finiteSlice.nonzero _ hf)
  obtain ⟨b, hinv, hb⟩ := exists_conjPlace_localInvariantPairing S hBinv hBinj
    (P.localComponent p) (P.localComponent (finitePlaceEquiv (fieldConj E) p)) hW hW'
    (P.localComponent_ne_bot p) (P.localComponent_ne_bot _)
  let α := AdelicGLTransport.localEquiv (r + 1) (fieldConj E) p
  let σ : Representation ℂ (FiniteLocalGL E (r + 1) (finitePlaceEquiv (fieldConj E) p))
      (P.localComponent p).Space :=
    (P.localComponent p).representation.comp α.toMonoidHom
  have hσI : σ.IsIrreducible :=
    (Langlands.isIrreducible_comp_continuousMulEquiv_iff (P.localComponent p).representation
      α).mpr hIp
  have hleft := invariantPairing_left_nondegenerate hσI b hinv hb
  have hright := invariantPairing_right_nondegenerate (σ := σ) hIq b hinv hb
  have hσS : Langlands.IsSmooth σ :=
    Langlands.isSmooth_comp α.toMonoidHom α.continuous (P.localComponent p).isSmooth
  exact nonempty_equiv_inverseTranspose_of_pairing _ r _ σ hAq hIq hσS b hinv hleft hright

end Langlands.Global.Harris
