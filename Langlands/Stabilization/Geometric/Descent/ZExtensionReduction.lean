import Langlands.Stabilization.Geometric.Descent.InvariantLeviTransport
import Langlands.Stabilization.Geometric.Descent.NoncentralTransport

/-! # Reduction to the group with simply connected derived group -/

noncomputable section

open CategoryTheory Langlands.Global
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {G H Q R : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {r : GlobalCentralExtension H R}
    {ζ : q.globalKernel.Character} {ξ : r.globalKernel.Character}
    {T : GeometricTests ζ S} {U : GeometricTests ξ S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}
    {M : CoefficientSystem.{0,0,0,0} F}

/-- Central data and tests for the actual ambient map of a `z`-extension.
The two coefficient settings are those used to transport the proper sums. -/
structure ZExtensionReduction (l : GlobalCentralExtension H G) (X : EllipticTransport M D E) where
  simplyConnected : H.toMultipleGroup.SimplyConnectedDerived
  torus : r.globalKernel.Z.toGrp ⟶ q.globalKernel.Z.toGrp
  preimage : ∀ i, IsPullback (r.globalKernel.embed i) torus (l.map i)
    (q.globalKernel.embed (l.index i))
  character : ξ = ζ.comap (Z := r.globalKernel) torus
  height : ∀ x : r.globalKernel.Domain S,
    l.pointsAt S x.1 x.2.val ∈ q.globalKernel.domain S (l.indicesAt S x.1)
  pullback : ∀ f (x : r.globalKernel.Domain S), (X.basis.test f).val x =
    f.val ⟨l.indicesAt S x.1, l.pointsAt S x.1 x.2.val, height x⟩
  labels : ExtensionLabels l X.basis
  weyl : ξ.WeylConstant S
  variation : E.LocalVariation elliptic
  adm : ∀ f, X.basis.test f ∈ U.adm → f ∈ T.adm
  J : T.space →ₗ[ℂ] ℂ
  J' : U.space →ₗ[ℂ] ℂ

namespace ZExtensionReduction

variable {l : GlobalCentralExtension H G} {X : EllipticTransport M D E}
    (Z : ZExtensionReduction l X)

/-- The root of the Levi induction with the two families of the specified solution. -/
def root (b : ∀ t, M.Lower t) : CentralTracePair F S where
  G := G
  H := H
  q := l
  Z := q.globalKernel
  Y := r.globalKernel
  torus := Z.torus
  preimage := Z.preimage
  ζ := ζ
  ξ := ξ
  character := Z.character
  T := T
  U := U
  D := D
  E := E
  P := X.basis
  height := Z.height
  pullback := Z.pullback
  C := X.left b
  B := X.right b
  J := Z.J
  J' := Z.J'

include Z in
/-- Reflection of admissibility follows from variation on the upper group
and the test isomorphism. -/
theorem reflect (a : D.Γ) (ha : E.admissibleΓ (X.basis.invariant a)) :
    D.admissibleΓ a := by
  obtain ⟨p, i⟩ := a
  let d : E.Γ := ⟨X.basis.part p, X.basis.gamma p i⟩
  have hn : ∃ f, E.invariant d f ≠ 0 := by
    by_contra! h
    exact (E.A d.1).ne_zero d.2 (Subtype.ext (LinearMap.ext h))
  obtain ⟨f, hf⟩ := hn
  have hp := (((localization E).2.2 Z.weyl).1 d).mp ha
  obtain ⟨_, _, v⟩ := Z.variation d.1 hp f
  obtain ⟨g, hg, _, _, he⟩ := v {d}
  obtain ⟨t, rfl⟩ := X.basis.test.surjective g
  have hd : (D.A p i).val t ≠ 0 := by
    rw [← X.basis.ordinary]
    have ht := he d (Finset.mem_singleton_self _)
    rw [ite_eq_left rfl] at ht
    exact fun h => hf (ht.symm.trans h)
  have hm : ¬ Disjoint (T.support t) (ζ.locus S p) := fun h =>
    hd ((localization D).1 p (D.A p i) t h)
  obtain ⟨y, hy, hy'⟩ := Set.not_disjoint_iff.mp hm
  have ht : G.AdmissibleSet S (T.support t) := Z.adm t hg
  apply Admissible.mono ht
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨y, hy, (X.weyl _ _ (D.liesOver ⟨p, i⟩) x hx y hy').symm⟩

variable {b : ∀ t, M.Lower t}

theorem extraction (hb : M.IsSolution b) : (Z.root b).Extraction := by
  obtain ⟨hl, hr, sl, sr⟩ := X.support hb
  refine ⟨?_, ?_, X.weyl, X.variation, fun a ha => (hl.1 a ha).2,
    fun a ha => (hr.1 a ha).2, Z.reflect⟩
  · intro Y hY
    apply (sl.1 Y hY).subset
    rintro p ⟨hp, hx⟩
    refine ⟨fun h => hp ?_, hx⟩
    change (D.A p).repr.symm ((X.left b).invariant elliptic p) = 0
    rw [h, map_zero]
  · intro Y hY
    apply (sr.1 Y hY).subset
    rintro p ⟨hp, hx⟩
    refine ⟨fun h => hp ?_, hx⟩
    change (E.A p).repr.symm ((X.right b).invariant elliptic p) = 0
    rw [h, map_zero]

/-- Combine the induction on Levis with the proper endoscopic comparison.
The distinguished pair supplies its own extraction proof. -/
theorem reduce (hlevi : InvariantLeviTransportStatement) (hb : M.IsSolution b)
    (L : LeviTraceSystem F S) (i : L.Index) (hi : L.pair i = Z.root b)
    (hex : L.Expansions) (hk : L.KernelIdentity) (hw : L.WeightedIdentity)
    (he : ∀ j, j ≠ i → (L.pair j).Extraction)
    (hu : H.toMultipleGroup.SimplyConnectedDerived → NoncentralComparison r (X.right b)) :
    NoncentralComparison q (X.left b) := by
  have hall : ∀ j, (L.pair j).Extraction := by
    intro j
    by_cases h : j = i
    · rw [h, hi]
      exact Z.extraction hb
    · exact he j h
  have hI := ((hlevi L hex hk hw hall).2 i).1
  rw [hi] at hI
  exact X.noncentral hb hI Z.weyl l Z.labels (hu Z.simplyConnected)

end ZExtensionReduction
end Langlands.Stabilization.Geometric.Descent
