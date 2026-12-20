import Langlands.Endoscopy.Weighted.InducedExtension
import Langlands.Endoscopy.Weighted.InducedRegularProof
import Langlands.Endoscopy.Weighted.OrbitalSupportProof
import Langlands.Endoscopy.Weighted.SemisimpleExtensionProof

/-! # The induced family: transport data and the identity of finite orbital support -/

noncomputable section
open Filter Topology CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.CharZeroLocalField
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t r e l s k

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {P : InducedRegular.{u,v,w,t,e,l} F}

namespace InducedClasses

variable (H : InducedClasses.{u,v,w,t,e,l,s,k} P)

/-- The diagrams of the unramified coefficient force matched classes on the
full Levi matching. -/
theorem matchedInvariants : MatchedInvariants P.L.allRows H.p H.q H.d :=
  P.L.U.matchedInvariants P.L.allRows P.L.p P.L.q P.L.value H.p H.q H.d
    fun j i k hk => H.diagrams j i k hk

/-- The ordinary classes over the stable classes form part of all ordinary classes. -/
theorem geometric_le :
    geometric P.A (fun c => classFilter H.p (H.d c)) ≤ geometric P.A (classFilter H.p) :=
  iSup_le fun c => le_iSup (fun y => geometricAt P.A (classFilter H.p y)) (H.d c)

/-- Ordinary geometric distributions over the stable classes have finite orbital support. -/
theorem onFiniteOrbits_of_mem {γ : Dist P.A}
    (hγ : γ ∈ geometric P.A (fun c => classFilter H.p (H.d c))) :
    H.ordinary.OnFiniteOrbits γ :=
  (orbitalSupport.{u,v,s}.2.2 P.A H.Y H.p H.ordinary γ).mp (H.geometric_le hγ)

/-- A stable geometric distribution has finite orbital support and conversely. -/
theorem mem_stable_iff (δ : Dist P.B) :
    δ ∈ geometric P.B (classFilter H.q) ↔ H.stable.OnFiniteOrbits δ :=
  orbitalSupport.{u,v,s}.2.2 P.B H.C H.q H.stable δ

/-- The local quotients are finite dimensional, so the germ hypotheses give the
local expansions on the restricted class data. -/
theorem localExpansions (h : P.Comparison) (m : MatchedInvariants P.L.allRows H.p H.q H.d)
    (hG : H.Germs) : (H.toClassData h m).LocalExpansions :=
  ⟨fun c => (orbitalSupport.{u,v,s}.2.1 P.A H.Y H.p H.ordinary (H.d c)).1,
    fun c hc => ⟨(orbitalSupport.{u,v,s}.2.1 P.B H.C H.q H.stable c).1, hG c hc⟩⟩

end InducedClasses

namespace InducedShifts

variable {H : InducedClasses.{u,v,w,t,e,l,s,k} P} (U : InducedShifts H)

/-- The unramified coefficient is invariant under the central translations
near one, so the full rows are translated with trivial multiplier. -/
theorem translatedRows :
    ∀ᶠ x in 𝓝 1, TranslatedRows P.L.allRows (U.a x) (U.b (torusMap U.D x)) 1 :=
  P.L.U.translatedRows P.L.allRows P.L.p P.L.q P.L.value U.a (fun x => U.b (torusMap U.D x))
    U.z U.z' U.cont U.cont' U.central U.diagrams U.source U.target

/-- The root bounds for the restricted characters. -/
theorem roots [CharZero F] (hp : 5 < residueChar F) :
    SmallRootCoordinates U.S ∧ TwistRoots F U.S U.S' U.D := by
  obtain ⟨hs, ht, -⟩ :=
    rootBounds.{t}.2.2 F P.rank P.dim P.bound hp U.I U.J U.S U.S' U.D U.restricted U.card
  exact ⟨hs, ht⟩

/-- The central shifts as data on the restricted classes of the regular comparison. -/
def toClassShifts [CharZero F] (hp : 5 < residueChar F) (h : P.Comparison)
    (m : MatchedInvariants P.L.allRows H.p H.q H.d) : ClassShifts (H.toClassData h m) where
  I := U.I
  J := U.J
  S := U.S
  S' := U.S'
  D := U.D
  roots := (U.roots hp).2
  small := (U.roots hp).1
  a := U.a
  b := U.b
  σ := U.σ
  χ := 1
  locally_constant := IsLocallyConstant.const 1
  rows := U.translatedRows
  continuous := U.continuous
  classes := U.classes
  z := U.inner
  weights := U.geometricAction.shiftWeights
  representatives := U.geometricAction.shiftRepresentatives
  W := U.W
  ordinary := U.ordinary
  covers := fun _ hγ => U.covers _ (H.onFiniteOrbits_of_mem hγ)
  auxiliary := fun δ hδ n => U.auxiliary δ ((H.mem_stable_iff δ).mp hδ) n

end InducedShifts

/-- The transport data for the induced family. -/
theorem inducedTransport : InducedTransportStatement.{u,v,w,t,e,l,s,k} := by
  intro F _ _ _ _ _ hp P H U
  obtain ⟨h, -, -⟩ := inducedRegular.{u,v,w,t,0,e,l}.2.2 F PUnit (fun _ => P)
  have m := H.matchedInvariants
  refine ⟨m, (U.roots hp).1, (U.roots hp).2, U.translatedRows, ?_⟩
  exact (semisimpleExtension.{u,v,w,t,0,s,k}.1 F (P.toRegular (h PUnit.unit))
    (H.toClassData (h PUnit.unit) m) (U.toClassShifts hp (h PUnit.unit) m)).2

/-- The identity and finite orbital support of the transfer for the induced family. -/
theorem inducedIdentity : InducedIdentityStatement.{u,v,w,t,r,e,l,s,k} := by
  intro F _ _ _ _ _ hp ι p hreg i H hG U δ hδ
  obtain ⟨h, -, hiff⟩ := inducedRegular.{u,v,w,t,r,e,l}.2.2 F ι p
  have m := H.matchedInvariants
  have hE := H.localExpansions (h i) m hG
  have hδ' : δ ∈ geometric (p i).B (classFilter H.q) := (H.mem_stable_iff δ).mpr hδ
  obtain ⟨hR, -⟩ := semisimpleExtension.{u,v,w,t,r,s,k}.1 F ((p i).toRegular (h i))
    (H.toClassData (h i) m) (U.toClassShifts hp (h i) m)
  refine ⟨H.onFiniteOrbits_of_mem ?_, ?_⟩
  · exact ((H.toClassData (h i) m).germSupports hE hR).map_le ⟨δ, hδ', rfl⟩
  · exact semisimpleExtension.{u,v,w,t,r,s,k}.2 F ι (fun i => (p i).toRegular (h i))
      (hiff.mp hreg) i (H.toClassData (h i) m) hE (U.toClassShifts hp (h i) m) δ hδ'

/-- MW II.4.4–8 for the induced family: transport of the central shifts and
equality of the two weighted forms on stable distributions of finite orbital support. -/
theorem inducedExtension : InducedExtensionStatement.{u,v,w,t,r,e,l,s,k} :=
  ⟨inducedTransport, inducedIdentity⟩

end Langlands.Endoscopy.Weighted.Unramified
