import Langlands.Endoscopy.TransferFactor.DualSimpleUniqueness
import Langlands.Endoscopy.TransferFactor.WeilRelativeSteps
import Langlands.Endoscopy.TransferFactor.SplittingChangeReduction
import Langlands.Endoscopy.TransferFactor.DualTitsCocycle
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.GroupScheme.Reductive.RootDatumWeylLift
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection

/-! # The embeddings `T̂ → Ĝ` of two admissible choices are conjugate under `Ĥ`

For admissible choices `c` (`IsQuasiSplitChoice`), the embedding `T̂ → Ĝ` is
`t ↦ jH(t ∘ f_* ∘ e_H)` for an isomorphism `e_H` of the pinned torus `T̄_H` of `H` onto `T_H` that
is conjugation by a point of `H(K)` (Langlands–Shelstad, *On the definition of transfer
factors*, §3.1). Two such isomorphisms differ by an element `w` of the Weyl group of the root
datum of the pinning. When `Ĥ` is a pinned dual group (`Cover.PinnedDualGroup`) whose simple
coroots have dual Tits elements, `w` acts on `jH(T̂_H)` by conjugation by an element of `Ĥ`, so
the two embeddings `T̂ → Ĝ` are conjugate under `Ĥ`.

* `exists_conj_weylDual`: if every simple coroot has a dual simple Tits element, every Weyl group
  element acts on `j(T̂)` by conjugation by an element of the dual group.
* `exists_weyl_cocharacterTransport`: two conjugating isomorphisms give transports
  `f_* ∘ e_H` and `f_* ∘ e_H'` that differ by a Weyl group element of the pinning of `H`.
* `Weil.exists_conj_dualTorus_of_isQuasiSplitChoice`: for the fixed data of
  `Weil.IsQuasiSplitTransferData` and the existence of dual simple Tits elements
  (`Cover.PinnedDualGroup.SimpleTitsExistsStatement`, a hypothesis), the embeddings `T̂ → Ĝ` of
  two admissible choices that differ only in `s_T`, the bases, the embedding and the simple root
  homomorphisms are conjugate by an element of `Ĥ`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

section WeylRealization

variable {W : Type*} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing I ℤ X Y}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : I → Multiplicative ℂ →* ComplexGL n}

variable [Finite I] [P.IsReduced] (b : P.Base)

/-- If every simple coroot of the base `b` has a dual simple Tits element, every element `ω` of
the Weyl group acts on `j(T̂)` as conjugation by an element of the dual group: the product of the
simple Tits elements along a word for `ω`. -/
theorem exists_conj_weylDual
    (hx : ∀ a ∈ b.support, IsDualRootHom grp j (P.coroot a) (x a))
    (hE : ∀ a ∈ b.support, ∃ m, IsDualSimpleTitsElement grp P j x a m) (ω : P.weylGroup) :
    ∃ g : ComplexGL n, (g, (1 : W)) ∈ grp ∧
      ∀ t, g * j t * g⁻¹ = j (DualTits.weylDual P ω t) := by
  obtain ⟨l, hl, -⟩ := Langlands.Group.RootBase.exists_list_length_eq b ω
  subst hl
  induction l with
  | nil => exact ⟨1, grp.one_mem, fun t => by simp [DualTits.weylDual_one]⟩
  | cons a l ih =>
    obtain ⟨g, hg, hgt⟩ := ih
    obtain ⟨m, hm⟩ := hE a a.2
    have hmg := hm.mem (hx a a.2)
    obtain ⟨u, -, -, hmt⟩ := hm
    refine ⟨m * g, ?_, fun t => ?_⟩
    · have e : ((m * g, (1 : W)) : ComplexGL n × W) = (m, 1) * (g, 1) := by
        ext <;> simp
      rw [e]
      exact grp.mul_mem hmg hg
    · rw [List.map_cons, List.prod_cons, DualTits.weylDual_mul, mul_inv_rev,
        show m * g * j t * (g⁻¹ * m⁻¹) = m * (g * j t * g⁻¹) * m⁻¹ by group, hgt, hmt]
      rfl

end WeylRealization

section Transport

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  (dH : GaloisPinningData F K H) {T TH : CommGroupScheme (Spec (CommRingCat.of F))}
  {iH : TH.toGrp ⟶ H}

omit [IsSepClosure F K] in
/-- If an automorphism `w` of the root datum of a split pinning acts on characters as
precomposition with `θ`, then it acts on cocharacters as postcomposition with `θ`. -/
private theorem coweightMap_eq_comp_of_weightMap {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] (p : SplitPinning G)
    {θ : p.torus ⟶ p.torus} {w : p.rootDatum.Aut} (hw : ∀ χ, w.weightMap χ = θ ≫ χ)
    (ν : cocharacterLattice p.torus) : w.coweightEquiv ν = ν ≫ θ := by
  apply (LinearMap.IsPerfPair.bijective_right p.rootDatum.toLinearMap).injective
  refine LinearMap.ext fun χ => ?_
  rw [LinearMap.flip_apply, LinearMap.flip_apply, ← RootPairing.Equiv.toLinearMap_weightEquiv,
    RootPairing.Equiv.weightEquiv_apply, hw, p.isRootDatum.1, latticePairing_comp_left]

/-- Two isomorphisms `e_H`, `e_H'` of the pinned torus of `H` onto `T_H` that are conjugations by
points of `H(K)` give transports of cocharacters that differ by a Weyl group element `ω` of the
root datum of the pinning: `f_* ∘ e_H = f_* ∘ e_H' ∘ ω`. -/
theorem exists_weyl_cocharacterTransport
    {h h' : affinePoints H (CommAlgCat.of F K)}
    {e e' : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH}
    (he : IsConjugatingIso dH iH h e) (he' : IsConjugatingIso dH iH h' e') (f : TH ⟶ T) :
    ∃ ω : dH.toSplitPinning.rootDatum.weylGroup, ∀ ν,
      cocharacterTransport dH e f ν =
        cocharacterTransport dH e' f (ω.val.toHom.coweightMap ν) := by
  obtain ⟨w, hw, hwχ⟩ := StarActionIndependence.exists_weyl_of_isNormalizingPoint
    dH.toSplitPinning (isNormalizingPoint_of_isConjugatingIso dH he he')
  refine ⟨⟨w, hw⟩, fun ν => ?_⟩
  have hco := coweightMap_eq_comp_of_weightMap dH.toSplitPinning hwχ ν
  change _ = cocharacterTransport dH e' f (w.coweightEquiv ν)
  rw [hco]
  simp only [cocharacterTransport, Iso.trans_inv, Iso.symm_inv]
  change ν ≫ _ = (ν ≫ e.hom ≫ e'.inv) ≫ e'.hom ≫ _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- If the dual torus `jH` of the pinning of `H` and simple root homomorphisms `xH` admit dual
simple Tits elements in `grp`, the embeddings `t ↦ jH(t ∘ f_* ∘ e_H)` and `t ↦ jH(t ∘ f_* ∘ e_H')`
for two conjugating isomorphisms are conjugate by an element of the dual group of `grp`. -/
theorem exists_conj_comp_cocharacterTransport
    {W : Type*} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
    [Finite dH.toSplitPinning.rootIndex] [dH.toSplitPinning.rootDatum.IsReduced]
    {jH : PinnedDualTorus dH →* ComplexGL n}
    {xH : dH.toSplitPinning.rootIndex → Multiplicative ℂ →* ComplexGL n}
    (hx : ∀ a ∈ dH.toSplitPinning.base.support,
      IsDualRootHom grp jH (dH.toSplitPinning.rootDatum.coroot a) (xH a))
    (hE : ∀ a ∈ dH.toSplitPinning.base.support,
      ∃ m, IsDualSimpleTitsElement grp dH.toSplitPinning.rootDatum jH xH a m)
    {h h' : affinePoints H (CommAlgCat.of F K)}
    {e e' : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH}
    (he : IsConjugatingIso dH iH h e) (he' : IsConjugatingIso dH iH h' e') (f : TH ⟶ T) :
    ∃ g : ComplexGL n, (g, (1 : W)) ∈ grp ∧ ∀ t : Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) →* ℂˣ,
      jH (t.comp (cocharacterTransport dH e' f).toMultiplicative) =
        g * jH (t.comp (cocharacterTransport dH e f).toMultiplicative) * g⁻¹ := by
  obtain ⟨ω, hω⟩ := exists_weyl_cocharacterTransport dH he he' f
  obtain ⟨g, hg, hgt⟩ := exists_conj_weylDual dH.toSplitPinning.base hx hE ω
  refine ⟨g⁻¹, ?_, fun t => ?_⟩
  · have e : ((g⁻¹, (1 : W)) : ComplexGL n × W) = (g, 1)⁻¹ := by
      ext <;> simp
    rw [e]
    exact grp.inv_mem hg
  · have key : t.comp (cocharacterTransport dH e f).toMultiplicative =
        DualTits.weylDual dH.toSplitPinning.rootDatum ω
          (t.comp (cocharacterTransport dH e' f).toMultiplicative) := by
      refine MonoidHom.ext fun y => ?_
      change t (Multiplicative.ofAdd (cocharacterTransport dH e f (Multiplicative.toAdd y))) =
        t (Multiplicative.ofAdd (cocharacterTransport dH e' f
          (ω.val.toHom.coweightMap (Multiplicative.toAdd y))))
      rw [hω]
    rw [key, ← hgt, inv_inv]
    group

end Transport

namespace Weil

section Choice

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} {D : EndoscopicDatum L aL} {q : W →* (K ≃ₐ[F] K)}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}

/-- For the fixed data of `Weil.IsQuasiSplitTransferData`, granted the existence of dual simple
Tits elements in pinned dual groups (`Cover.PinnedDualGroup.SimpleTitsExistsStatement`): if the
choices `c` and the choices obtained from `c` by replacing `s_T`, the bases, the embedding
`T̂ → Ĝ` and the simple root homomorphisms are both admissible, the two embeddings `T̂ → Ĝ` are
conjugate by an element of `Ĥ = 𝓗 ∩ Ĝ`. -/
theorem exists_conj_dualTorus_of_isQuasiSplitChoice
    (hE : Cover.PinnedDualGroup.SimpleTitsExistsStatement.{u, u, u})
    (hD : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    {sT : Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ}
    {base : c.rootDatum.Base} {baseH : c.rootDatumH.Base}
    {dualTorus : (Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ) →*
        ComplexGL L.n}
    {rootHom : rootFinset K c.inclusion → Multiplicative ℂ →* ComplexGL L.n}
    {rootHomH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding →
      Multiplicative ℂ →* ComplexGL L.n}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
      { c with
        sT := sT, base := base, baseH := baseH, dualTorus := dualTorus, rootHom := rootHom,
        rootHomH := rootHomH }) :
    ∃ g : ComplexGL L.n, (g, (1 : W)) ∈ D.group ∧ ∀ t, dualTorus t = g * c.dualTorus t * g⁻¹ := by
  obtain ⟨xH, hH, Ĥ, -, hjH, hxH, -⟩ := hD.dualH
  obtain ⟨h, e, he, hdt⟩ := hc.dualTorus_eq
  obtain ⟨h', e', he', hdt'⟩ := hc'.dualTorus_eq
  have : dH.toSplitPinning.rootDatum.IsReduced := dH.toSplitPinning.isReduced
  have hx : ∀ a ∈ dH.toSplitPinning.base.support,
      IsDualRootHom D.group jH (dH.toSplitPinning.rootDatum.coroot a) (xH a) := by
    intro a ha
    rw [hjH, hxH]
    exact Ĥ.isDualRootHom ha
  have hE' : ∀ a ∈ dH.toSplitPinning.base.support,
      ∃ m, IsDualSimpleTitsElement D.group dH.toSplitPinning.rootDatum jH xH a m := by
    rw [hjH, hxH]
    exact hE F K _ _ _ _ W ⟨L.n, D.group, hH⟩ Ĥ
  obtain ⟨g, hg, hgt⟩ := exists_conj_comp_cocharacterTransport dH hx hE' he he' c.embedding
  exact ⟨g, hg, fun t => by rw [hdt' t, hdt t, hgt]⟩

end Choice

end Weil

end Langlands.Endoscopy.TransferFactor
