import Langlands.Endoscopy.GenericIntertwining.SplitBCArthurInverseStatement
import Langlands.Endoscopy.Classical.TitsRootActionProof
import Langlands.Correspondence.HenniartUnramified.Extension

/-! # Reduction of `SplitBCArthurInverseStatement` to its two inputs

`ClassicalModelInverseStatement` and `SplitBCNormalizedConjugationStatement` together imply
`SplitBCArthurInverseStatement`. Three private lemmas supply the side conditions: `D.toLevi`
and the pullback `x̃⁻¹ E x̃` of a Weyl lift `x : Lift D (std j)` lie in
`P(D.M) = parabolicsWithLevi std D.M`, and a signed permutation relative from `L` to `M`
carries the split central lattice of `L` onto that of `M`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General ClassicalTits Correspondence
open EvenOrthogonal (Cuts)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

universe u v a y

section Parabolics

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {ι : Type*}

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- A standard parabolic `std i`, regarded as a decomposition with its own Levi factor, lies in
`P((std i).M)`: take `g = 1`. -/
private theorem toLevi_mem_parabolicsWithLevi (std : ι → Parabolic G) (i : ι) :
    (std i).toLevi ∈ parabolicsWithLevi std (std i).M :=
  ⟨i, 1, conjugateSubgroup_eq 1 (fun x => by simp),
    conjugateSubgroup_eq 1 (fun x => by simp), conjugateSubgroup_eq 1 (fun x => by simp)⟩

omit [LocallyCompactSpace G] in
/-- For a Weyl lift `x : Lift D (std j)`, the pullback `x̃⁻¹ (std j) x̃` lies in `P(D.M)`:
take `g = x̃⁻¹`. -/
private theorem Lift.pullback_mem_parabolicsWithLevi (std : ι → Parabolic G) {D : Parabolic G}
    {j : ι} (x : Lift D (std j)) : x.pullback ∈ parabolicsWithLevi std D.M :=
  ⟨j, x.rep⁻¹, conjugateSubgroup_eq x.rep⁻¹ x.levi_iff, rfl, rfl⟩

end Parabolics

/-- If `w` is relative from `L` to `M`, then `w` carries the split central lattice of `L`
onto that of `M`: `w z ∈ X(M)` iff `z ∈ X(L)`. The Galois actions are intertwined by `w`, the
positive Levi coroots of `M` are the images under `w` of those of `L`, and `w` preserves the
dot product. -/
private theorem Levi.act_mem_splitCenter_iff {k : Kind} {n : ℕ} {L M : Levi k n} {w : Signed n}
    (h : L.Relative M w) (z : Lattice n) :
    w.act z ∈ M.splitCenter ↔ z ∈ L.splitCenter := by
  obtain ⟨-, hgal, hpos⟩ := h
  change (M.galois.act (w.act z) = w.act z ∧ ∀ r ∈ M.pos, dotProduct r (w.act z) = 0) ↔
    (L.galois.act z = z ∧ ∀ r ∈ L.pos, dotProduct r z = 0)
  constructor
  · rintro ⟨hz₁, hz₂⟩
    refine ⟨Coroot.act_injective w ?_, fun r hr => ?_⟩
    · rw [hgal]
      exact hz₁
    · have hr' : w.act r ∈ M.pos := hpos ▸ Finset.mem_image_of_mem _ hr
      have := hz₂ (w.act r) hr'
      rwa [Signed.dotProduct_act] at this
  · rintro ⟨hz₁, hz₂⟩
    refine ⟨by rw [← hgal, hz₁], fun r hr => ?_⟩
    rw [← hpos] at hr
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
    rw [Signed.dotProduct_act]
    exact hz₂ r' hr'

/-- `ClassicalModelInverseStatement` and `SplitBCNormalizedConjugationStatement` imply
`SplitBCArthurInverseStatement`. -/
theorem splitBCArthurInverse_of_inputs
    (inv : ClassicalModelInverseStatement.{u,v,a,u,u,y})
    (conj : SplitBCNormalizedConjugationStatement.{u,v,y}) :
    SplitBCArthurInverseStatement.{u,v,a,y} := by
  intro p _ F ψ C ψF μF N b n c₁ c₂ wt pair cont K hform w w' haw haw' hrel hrel' hcomp
    P x c A R hW hFold S hS m φ hφ ρ ξ τ Mo hs J hJp hJpin hJs hJt r s t hpr hps ht pr
    V _ _ π Jπ Jπ' s₀ hK hKo hrK hIw hadm hirr hocc hM₁ hR₁ hM₂ hR₂ Rπ Rπ' hmult hid
    B f y
  -- `π_{s₀}` is a character twist of `π`, hence irreducible.
  have hirr' : (unramifiedTwist π (splitBCBlockValuation F b c₁)
      ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀).IsIrreducible :=
    Langlands.FiniteRepresentation.SplitDegree.isIrreducible_twist _ π hirr
  -- `D = std c₁`, `r̃⁻¹ D' r̃` and `t̃⁻¹ D t̃` lie in `S₁ = P(M₁)`.
  have hD : (SplitBC.standardParabolic (b := b) F c₁).toLevi ∈
      parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c₁).M :=
    toLevi_mem_parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d) c₁
  have hr : r.pullback ∈ parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
      (SplitBC.standardParabolic (b := b) F c₁).M :=
    Lift.pullback_mem_parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d) r
  have htp : t.pullback ∈ parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
      (SplitBC.standardParabolic (b := b) F c₁).M :=
    Lift.pullback_mem_parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d) t
  -- The conjugation relation for `x = r`, `a = w`: the Tits reading of `r̃` is the first
  -- component of `Pinned`, and the split-centre condition follows from `Relative`.
  have hconj := conj F b n c₁ c₂ μF N wt pair cont w r K π Jπ Jπ' s₀ hpr.1
    (Levi.act_mem_splitCenter_iff hrel) hK hKo hrK hIw hadm hirr hM₁ hR₁ hM₂ hR₂
  -- The first conjunct of `ClassicalModelInverseStatement` at `F₀ = F`, `E = baseExtension F`.
  have hmodel := (inv F (baseExtension F) ψ C).1
  have hBC := @hmodel F (PadicClassical.baseAlgebra F F.Carrier) b n c₁ c₂
  have hdata := hBC hform w w' haw haw' hrel hrel' hcomp P x c A R hW hFold S hS φ hφ ρ ξ τ Mo
    hs J hJp hJpin hJs hJt r s t hpr hps ht pr (unramifiedTwist π (splitBCBlockValuation F b c₁)
      ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀) hirr'
  -- The three same-Levi instances: multiplicativity at `D, r̃⁻¹D'r̃, t̃⁻¹Dt̃`, `R_{D|D} = 1`,
  -- and conjugation at `(r̃⁻¹D'r̃, t̃⁻¹Dt̃) ↦ (D', s̃⁻¹Ds̃)`.
  have hfinal := hdata hocc Rπ Rπ' (hmult _ hD _ hr _ htp) (hid _ hD)
    (hconj r.pullback t.pullback (SplitBC.standardParabolic (b := b) F c₂).toLevi s.pullback
      r.transports_pullback pr.transports_pullback)
  exact hfinal f y

end Langlands.Endoscopy.GenericIntertwining
