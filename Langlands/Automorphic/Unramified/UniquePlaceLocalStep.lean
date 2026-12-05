import Langlands.Global.AdelicFunctoriality.UniquePlaceCompletion
import Langlands.Global.CompletionPadicTower
import Langlands.Correspondence.HenniartCyclicBaseChange

/-!
# The local cyclic step at a place with a single place above it

Let `E/F` be a Galois extension of number fields in one universe, `v` a finite place of `F`
and `w` the only place of `E` above `v`. The extension `E_w/F_v` is Galois and its degree
equals `[E : F]` by the local degree formula at `v`. When `[E : F]` is prime this gives a
cyclic prime-degree step whose base and top are the completions, packaged over the residue
characteristic `p`, and whose embedding is the completion map.
-/

noncomputable section

universe u

set_option autoImplicit false

open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

/-- The completion map `F_v → E_w` as a homomorphism of `ℚ_p`-algebras, for the completions
packaged over a prime `p` equal to their residue characteristic. -/
def completionPadicAlgHomAt (v : FinitePlace F) (w : FinitePlacesAbove E v)
    {p : ℕ} [Fact p.Prime] (hpF : residuePrime v = p) (hpE : residuePrime w.1 = p) :
    letI := (padicFieldAt v hpF).algebra
    letI := (padicFieldAt w.1 hpE).algebra
    (padicFieldAt v hpF).Carrier →ₐ[Padic p] (padicFieldAt w.1 hpE).Carrier :=
  letI := (padicFieldAt v hpF).algebra
  letI := (padicFieldAt w.1 hpE).algebra
  { toRingHom := FiniteExtension.completionMap v w.1
    commutes' := fun r => by
      subst hpF
      exact congrFun (congrArg DFunLike.coe (completionMap_comp_padicMap v w.1)) r }

@[simp]
theorem completionPadicAlgHomAt_apply (v : FinitePlace F) (w : FinitePlacesAbove E v)
    {p : ℕ} [Fact p.Prime] (hpF : residuePrime v = p) (hpE : residuePrime w.1 = p)
    (x : v.adicCompletion F) :
    completionPadicAlgHomAt v w hpF hpE x = FiniteExtension.completionMap v w.1 x :=
  rfl

/-- The cyclic prime-degree step `E_w/F_v` at a finite place `v` with a single place `w`
above it, for `E/F` Galois of prime degree. Its base and top are the completions
`padicFieldAt v hpF` and `padicFieldAt w hpE`, and its embedding is the completion map. -/
def uniquePlaceStep [IsGalois F E] (hprime : (Module.finrank F E).Prime)
    (v : FinitePlace F) (w : FinitePlacesAbove E v) (hw : ∀ w' : FinitePlacesAbove E v, w' = w)
    {p : ℕ} [Fact p.Prime] (hpF : residuePrime v = p) (hpE : residuePrime w.1 = p) :
    Henniart.Numerical.CyclicPrimeStep.{u} p where
  base := padicFieldAt v hpF
  top := padicFieldAt w.1 hpE
  embedding := completionPadicAlgHomAt v w hpF hpE
  isGalois := isGalois_adicCompletion v w.1
  card_prime := by
    have := isGalois_adicCompletion v w.1
    have := FiniteExtension.local_finite v w.1
    change (Nat.card (w.1.adicCompletion E ≃ₐ[v.adicCompletion F] w.1.adicCompletion E)).Prime
    rw [IsGalois.card_aut_eq_finrank, localDegree_eq_global_of_unique w hw]
    exact hprime

@[simp]
theorem uniquePlaceStep_base [IsGalois F E] (hprime : (Module.finrank F E).Prime)
    (v : FinitePlace F) (w : FinitePlacesAbove E v) (hw : ∀ w' : FinitePlacesAbove E v, w' = w)
    {p : ℕ} [Fact p.Prime] (hpF : residuePrime v = p) (hpE : residuePrime w.1 = p) :
    (uniquePlaceStep hprime v w hw hpF hpE).base = padicFieldAt v hpF :=
  rfl

@[simp]
theorem uniquePlaceStep_top [IsGalois F E] (hprime : (Module.finrank F E).Prime)
    (v : FinitePlace F) (w : FinitePlacesAbove E v) (hw : ∀ w' : FinitePlacesAbove E v, w' = w)
    {p : ℕ} [Fact p.Prime] (hpF : residuePrime v = p) (hpE : residuePrime w.1 = p) :
    (uniquePlaceStep hprime v w hw hpF hpE).top = padicFieldAt w.1 hpE :=
  rfl

theorem uniquePlaceStep_embedding_apply [IsGalois F E] (hprime : (Module.finrank F E).Prime)
    (v : FinitePlace F) (w : FinitePlacesAbove E v) (hw : ∀ w' : FinitePlacesAbove E v, w' = w)
    {p : ℕ} [Fact p.Prime] (hpF : residuePrime v = p) (hpE : residuePrime w.1 = p)
    (x : v.adicCompletion F) :
    (uniquePlaceStep hprime v w hw hpF hpE).embedding x = FiniteExtension.completionMap v w.1 x :=
  rfl

/-- The degree of the step is the global degree `[E : F]`. -/
theorem uniquePlaceStep_degree [IsGalois F E] (hprime : (Module.finrank F E).Prime)
    (v : FinitePlace F) (w : FinitePlacesAbove E v) (hw : ∀ w' : FinitePlacesAbove E v, w' = w)
    {p : ℕ} [Fact p.Prime] (hpF : residuePrime v = p) (hpE : residuePrime w.1 = p) :
    (uniquePlaceStep hprime v w hw hpF hpE).degree = Module.finrank F E :=
  localDegree_eq_global_of_unique w hw

end Langlands.Automorphic.Unramified
