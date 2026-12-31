import Langlands.Endoscopy.Weighted.ArcTranslations
import Langlands.Endoscopy.Weighted.TwistedRootRestrictionProof

/-! # Pinned changes of coordinates and the two unit forms -/

noncomputable section
open Filter Topology MeasureTheory CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.CharZeroLocalField Langlands.LocalField
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted.Unramified
open LogGerm OrbitalGerm OrbitalTranslation Langlands.GroupScheme.RelativeRoot

universe t v w e s d m x y f g a₁ a₂ a₃
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000

variable {I J : Type} [Fintype I] [Fintype J]
namespace DiagramCoordinates
variable {K : Type t} [Field K] {G H L : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] {X : Type*}
  {Q : TwistedSpace (rationalPoints H) X} {U : PinningClasses H Q}
  {θ : G ≅ G} {C : ShiftCoordinates K I} (W : U.PinnedLevi L C.T θ)
  (B : ShiftCoordinates K J) (j : B.T.toGrp ⟶ U.pin.torus.toGrp)
  (E : DiagramCoordinates W.twist (Iso.refl H))

/-- Compare the full diagram tori with the pinned tori. On the centers the
changes of coordinates respect the chosen inclusions in the groups. -/
structure PinChange where
  u : W.p.torus.toGrp ≅ E.src.T.toGrp
  v : U.pin.torus.toGrp ≅ E.tgt.T.toGrp
  source : W.k ≫ u.hom ≫ E.src.j = W.k ≫ W.p.inclusion
  target : j ≫ v.hom ≫ E.tgt.j = j ≫ U.pin.inclusion
  pull : ∀ χ, characterLattice.comapHom (u.hom ≫ E.ξ ≫ v.inv) χ = W.lattice χ

private theorem pull_comp {A B C : CommGroupScheme (Spec (CommRingCat.of K))}
    (f : A.toGrp ⟶ B.toGrp) (g : B.toGrp ⟶ C.toGrp) (χ : characterLattice C) :
    characterLattice.comapHom (f ≫ g) χ =
      characterLattice.comapHom f (characterLattice.comapHom g χ) :=
  Category.assoc (Additive.ofMul f : A ⟶ B) (Additive.ofMul g : B ⟶ C) χ

variable {W B j E}
/-- Restriction of the common lattice map computes the central map in every chart. -/
def PinChange.restriction (p : E.PinChange W B j) (D : J → I → ℤ)
    (hr : ∀ χ, C.coord (characterLattice.comapHom W.k (W.lattice χ)) =
      pullChar D (B.coord (characterLattice.comapHom j χ))) : E.Restriction W B j D where
  a := W.k ≫ p.u.hom
  src := by rw [Category.assoc, p.source]
  tgt := by
    have h : W.k ≫ p.u.hom ≫ E.ξ ≫ p.v.inv = C.matrixMap B D ≫ j := by
      suffices (Additive.ofMul (W.k ≫ p.u.hom ≫ E.ξ ≫ p.v.inv) : C.T ⟶ U.pin.torus) =
          Additive.ofMul (C.matrixMap B D ≫ j) from congrArg Additive.toMul this
      apply U.pin.isSplitTorus.hom_ext_of_characters
      intro χ
      change characterLattice.comapHom (W.k ≫ p.u.hom ≫ E.ξ ≫ p.v.inv) χ =
        characterLattice.comapHom (C.matrixMap B D ≫ j) χ
      rw [pull_comp, p.pull, pull_comp]
      exact C.coord.injective ((hr χ).trans (C.matrixMap_pull B D _).symm)
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, p.target] using
      congrArg (fun f => f ≫ p.v.hom ≫ E.tgt.j) h

end DiagramCoordinates

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {P : InducedRegular.{t,v,w,t,e,t} F} {H : InducedClasses.{t,v,w,t,e,t,s,t} P}

/-- Equisingular germs from matched slice charts using the same rows as the
auxiliary shift calculation. -/
theorem MatchedSlices.germs [CharZero F] {rows : ∀ n, AuxiliaryRows (P.aux n) H.q P.L.ambient}
    (B : MatchedSlices H rows) (ha : ∀ g, ‖(H.ordinary.ω g : ℂ)‖ = 1)
    (hl : ∀ n g, ‖((rows n).O.ω g : ℂ)‖ = 1) : H.Germs := by
  let _ := H.topIndex
  apply auxiliaryGerms.{t,v,w,t,e,t,s,t}.2.2 F P H
  intro c hc
  obtain ⟨⟨D₀, hM, hD₀⟩, hD⟩ := B.slices c hc
  refine ⟨⟨D₀, hM, hD₀.atClass ha⟩, fun n => ?_⟩
  obtain ⟨Dn, hDn⟩ := hD n
  exact ⟨{ height := (rows n).height
           Y := (rows n).Y
           p := (rows n).p
           O := (rows n).O
           d := fun x => (rows n).action x ∘ (rows n).d
           lift := fun x => (rows n).localLift H.q_cont H.dense H.eval_cont x c
           slices := Dn
           regularity := fun x => (hDn x).atClass (hl n) }⟩

variable [TopologicalSpace P.L.X] [TopologicalSpace P.L.X']
  [IsTopologicalGroup P.L.M'] [MeasurableSpace P.L.M'] [BorelSpace P.L.M']

set_option backward.isDefEq.respectTransparency false

/-- Point and class models at the pinned tori, independent of a matrix or
exceptional characters. Each geometric chart is compared on the full tori. -/
structure PinnedCenters (H : InducedClasses.{t,v,w,t,e,t,s,t} P) [TopologicalSpace H.K]
    [IsAlgClosed H.K] (I J : Type) [Fintype I] [Fintype J] where
  dg : Measure P.M
  dh : Measure P.L.M'
  [haar : dg.IsHaarMeasure]
  [haar' : dh.IsHaarMeasure]
  Z : Torus F I →* P.M
  A : Rational P.A P.L.P dg P.L.ω P.L.p
  labels : A.LabelSpace H.p Z
  B : OrbitalTranslation.Stable.{t,v,t,t,d} P.B P.L.Q dh P.L.q
  L : GroupScheme (Spec (CommRingCat.of H.K))
  L' : GroupScheme (Spec (CommRingCat.of H.K))
  [affine : IsAffineHom L.X.hom]
  [affine' : IsAffineHom L'.X.hom]
  X : Type t
  Q : TwistedSpace (rationalPoints L') X
  embed : P.L.X' → X
  E : StableProjection Q embed H.C
  M : CentralMotion E P.L.Q (Torus F J)
  presentation : CentralMotion.Presentation E B H.q
  preserved : ∀ t, B.chart.Preserved P.L.Q (M.z t)
  transport : ∀ t i j, P.L.Q.left (M.z t) (P.L.q i) = P.L.q j → ∀ a b,
    P.L.Q.IsConjugate ⊤ (P.L.Q.left (M.z t) (B.rep i a)) (B.rep j b) →
      ∃ g, (B.orbit i a).Transport (B.orbit j b) (M.z t) g
  C : ShiftCoordinates H.K I
  C' : ShiftCoordinates H.K J
  U : PinningClasses L' Q
  j : C'.T.toGrp ⟶ U.pin.torus.toGrp
  θ : H.G ≅ H.G
  W : U.PinnedLevi L C.T θ
  folding : W.Folding
  levi : H.M = torusCentralizer (W.k ≫ W.p.inclusion ≫ W.i)
  geom : ∀ t, M.geom t = rationalPoints.map U.pin.inclusion (rationalPoints.map j (C'.point H.emb t))
  semisimple : ∀ x : E.ss, U.Semisimple (embed x.val)
  cont : ∀ a : Γ(L'.X.left, ⊤), Continuous fun x =>
    (Scheme.ΓSpecIso (CommRingCat.of H.K)).hom.hom ((U.coord (embed x)).left.appTop.hom a)
  rep : ∀ c, ∃ x : E.ss, E.π x = c ∧ W.source.quotient.chart.Represents (embed x.val) (H.y c)
  atlas : DiagramAtlas.{t,t,v,d} P.L W.twist (Iso.refl L')
  change : ∀ i, (atlas.coord i).PinChange W C' j
  source : ∀ r y, atlas.src (P.L.P.left (Z r) y) =
    rationalPoints.map (W.k ≫ W.p.inclusion) (C.point H.emb r) * atlas.src y
  target : ∀ x, atlas.tgt x = U.coord (embed x)

namespace PinnedCenters
attribute [local instance] affine affine' haar haar'
variable [TopologicalSpace H.K] [IsAlgClosed H.K] (V : PinnedCenters.{t,v,w,e,s,d} H I J)
  {D : J → I → ℤ}
  (pull : ∀ χ, V.C.coord (characterLattice.comapHom V.W.k (V.W.lattice χ)) =
    pullChar D (V.C'.coord (characterLattice.comapHom V.j χ)))

include pull in
theorem compatible (r : Torus F I) : V.atlas.Compatible (V.Z r) (V.M.z (torusMap D r)) := by
  refine ⟨_, V.W.central_point (V.C.point H.emb r), V.M.geom (torusMap D r), ?_, V.source r, ?_⟩
  · intro i
    rw [V.geom]
    exact DiagramCoordinates.Restriction.matches V.W V.C' V.j D (V.atlas.coord i)
      ((V.change i).restriction D pull) H.emb r
  · intro x
    rw [V.target, V.target, V.M.extend]
    have h (g : rationalPoints V.L') (b : V.X) : V.U.coord (V.Q.left g b) = g * V.U.coord b := by
      nth_rw 1 [← V.U.left_coord b]
      rw [← V.Q.mul_left, V.U.coord_left]
    exact h _ _

attribute [local instance] AuxiliaryRows.ClassLift.group AuxiliaryRows.ClassLift.top
  AuxiliaryRows.ClassLift.tg AuxiliaryRows.ClassLift.meas AuxiliaryRows.ClassLift.borel
  AuxiliaryRows.ClassLift.topX AuxiliaryRows.ClassLift.grp

variable [CharZero F] [T2Space H.K] [SecondCountableTopology P.L.M'] [LocallyCompactSpace P.L.M']
  {S : Finset (I → ℤ)} {S' : Finset (J → ℤ)}

include pull in
/-- Recover both unit forms from projected ordinary charts, with a common
parameter on the split centers. -/
theorem eq_iff_regular (pair : PairedArcs F S S' D)
    (roots_mem : ∀ χ ∈ roots (V.W.k ≫ V.W.p.inclusion ≫ V.W.i), V.C.coord χ ∈ S)
    (rows : ∀ n, AuxiliaryRows (P.aux n) H.q P.L.ambient)
    (lift : ∀ n, AuxiliaryRows.ClassLift.{t,v,t,s,t} (rows n) V.M.σ)
    (matched : MatchedSlices H rows)
    (T : ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      P.R H.ordinary P.dim S V.A.chart P.L.P V.Z V.labels.action)
    (U : ∀ n, ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      (P.aux n).ordinary (rows n).O P.dim S'
      (lift n).A.chart (lift n).P (lift n).M.z (lift n).M.σ) :
    H.endoscopicUnit = H.transferredUnit ↔
      ∀ j, (P.sums j).endoscopic = (P.sums j).transferred := by
  let _ := P.top.t2
  let _ := P.top.lc
  let _ := P.top.sc
  have hM : IsClosed (P.M : Set P.R.G) := by
    rw [P.levi]
    exact Set.isClosed_centralizer _
  let _ : LocallyCompactSpace P.M := hM.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : SecondCountableTopology P.M :=
    hM.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  obtain ⟨a, W, hz, hl, hc, src⟩ := V.labels.translations
  obtain ⟨b, _, tgt, cls⟩ := V.M.translations V.B V.presentation V.preserved V.transport
  have hc' : Continuous (torusMap (F := F) D) := continuous_pi fun j => continuous_eval (D j)
  let A : ArcTranslations H S D := {
    a := a
    b := b
    σ := V.M.σ
    continuous := V.M.continuous
    classes := cls
    rows := P.L.U.translatedRows P.L.allRows P.L.p P.L.q P.L.value a (fun x => b (torusMap D x))
      V.Z (V.M.z.comp (torusMap D)) V.labels.cont (V.M.cont.comp hc') V.labels.central
      (fun r => V.atlas.diagrams (V.compatible pull r)) src
      (fun r => V.atlas.target (V.compatible pull r) _ (tgt _))
    geometric := by
      rw [V.levi]
      exact ⟨_, V.W.geometricAction V.E V.folding H.emb V.M V.semisimple V.cont V.C' V.j D
        pull V.geom S roots_mem H.y V.rep⟩ }
  have ho := T.descent_of_bound twistedRootRestriction P.bound W hz hl hc
  refine A.eq_iff_regular pair V.M.tendsto rows matched.germs
    (R' := fun n => (U n).characters) T.within (fun n => (U n).within)
    (ho.apply a (by intro t f; rw [← hc, W.pull, hz])) ?_
  intro n
  exact (lift n).motion (b := b) (fun t j => ⟨cls t j, (tgt t j).2⟩)
    ((lift n).of_projected_bound twistedRootRestriction P.bound (U n))

end PinnedCenters
end Langlands.Endoscopy.Weighted.Unramified
