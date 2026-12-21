import Langlands.Endoscopy.Weighted.LocalModel
import Langlands.Endoscopy.Weighted.LocalModelDirections
import Langlands.Endoscopy.Weighted.LocalModelParabolics
import Langlands.Endoscopy.Weighted.LocalModelIntegral
import Langlands.Endoscopy.Weighted.LocalModelWeyl
import Langlands.GroupScheme.Rational.RationalCocharacterParabolicModels
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Dynamic.CentralizerRootsProof
import Langlands.GroupScheme.Reductive.SplitIsogenyLocalLevis

/-! # The rational Levi cut out by an invariant direction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Langlands.LinearAlgebra
open scoped ValuativeRel CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
local notation "K" => SeparableClosure F

local instance affineBaseChangeLevi {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] : IsAffineHom ((GroupScheme.baseChange
      (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

/-- Cut out the Levi in the given ambient group and realize its chamber using the
second invariant direction. The single ambient integral torus serves both groups. -/
theorem of_ambient {p : ℕ} [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hd : LeviDirections ρ S) (hG : IsQuasiSplit G) (B : IntegralModel ↥𝒪[F] F G)
    (hB : B.IsSmooth)
    (hs : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj B.group))
    (Q : GaloisPinningData F K G) [IsAffineHom Q.torus.toGrp.X.hom]
    (hq : IsMaximalTorus Q.inclusion) (A : LeviCoordinates Q.toSplitPinning D Set.univ)
    (ha : RationalKostant.Compatible π ρ Q A)
    (T : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (j : T.toGrp ⟶ B.group)
    (hT : RelativeTorus.IsTorus T.toGrp) (hj : IsClosedSubgroup j)
    (hm : IsMaximalTorus (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj T)
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j))
    (t : (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T ≅ Q.torus)
    (ht : (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map j ≫ B.genericIso.hom =
      CommGroupScheme.groupHom t.hom ≫ Q.inclusion) :
    ∃ C : LocalLevi π ρ S, IsQuasiSplit C.G ∧ IsQuasiSplit C.M ∧ C.Integral := by
  classical
  obtain ⟨⟨z, hz, hzero⟩, y, hy, hreg⟩ := hd
  obtain ⟨cut, hcut⟩ := exists_direction ha z hz
  obtain ⟨ν, hν⟩ := exists_direction ha y hy
  let b := algebraBaseMap F K
  let c := GroupScheme.baseChange b
  let cutK := cocharacterLattice.baseChange b Q.torus cut
  let R := orthogonalRootPairing Q.rootDatum cutK
  have hindices (a : Q.rootIndex) :
      a ∈ orthogonalIndices Q.rootDatum cutK ↔ (A.index a).val ∈ S := by
    change Q.rootDatum.root' a cutK = 0 ↔ _
    rw [hcut, hzero]
  let e : orthogonalIndices Q.rootDatum cutK ≃ S :=
    (A.index.trans (Equiv.Set.univ D.I)).subtypeEquiv hindices
  have hRreg (a : orthogonalIndices Q.rootDatum cutK) :
      R.root' a (cocharacterLattice.baseChange b Q.torus ν) ≠ 0 := by
    change Q.rootDatum.root' a.val _ ≠ 0
    rw [hν]
    exact hreg _ ((hindices a.val).mp a.property)
  let U := Dynamic.rationalParabolicModel hG.isConnectedReductive
    (CommGroupScheme.groupHom cut ≫ Q.inclusion)
  let i := U.m ≫ U.p
  have hi : IsClosedSubgroup i := U.levi.isClosedSubgroup.comp U.parabolic.isClosedSubgroup
  let m := Dynamic.torusFactor Q.inclusion (CommGroupScheme.groupHom cut) U.centralizer_rep
  have hmi : m ≫ i = Q.inclusion := Dynamic.torusFactor_comp _ _ U.centralizer_rep
  have hmax : IsMaximalTorus m := IsMaximalTorus.of_comp hi (by rwa [hmi])
  have ht' : (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map j ≫ B.genericIso.hom =
      CommGroupScheme.groupHom t.hom ≫ m ≫ i := by rwa [hmi]
  obtain ⟨charts⟩ := LocalParabolics.nonempty_of_integralTorus hG.isConnectedReductive hs
    (i := i) ⟨U.P, U.p, U.m, U.parabolic, U.levi, rfl⟩ hmax j hT t ht'
  have hM := U.levi.isConnectedReductive
  have : IsAffineHom U.M.X.hom := hM.isAffineHom
  have : IsAffine U.M.X.left := isAffine_of_isAffineHom U.M.X.hom
  have : Smooth U.M.X.hom := hM.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.isConnectedReductive.smooth
  have hMK : IsConnectedReductive (c.obj U.M) := connectedReductiveFieldExtensionStatement F K U.M hM
  have hrep := U.centralizer_rep.baseChange b
  rw [← Dynamic.centralizer_baseChange, Dynamic.baseChangeCocharacter_comp,
    ← cocharacterLattice.groupHom_baseChange_dynamic] at hrep
  have hmK : c.map m ≫ c.map i = c.map Q.inclusion := by rw [← c.map_comp, hmi]
  have hmaxK : IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj Q.torus) (c.map m) :=
    IsMaximalTorus.of_comp (hi.baseChange b) (by rw [hmK]; exact Q.isMaximalTorus)
  have hroots := dynamicCentralizerRoots K _ Q.isConnectedReductive _ Q.isSplitTorus _
    Q.isMaximalTorus cutK _ (c.map i) (hi.baseChange b) hrep hMK (c.map m) hmK
  have hR : IsRootDatumOf (T := (CommGroupScheme.baseChange b).obj Q.torus) (c.map m) R :=
    Q.isRootDatum.orthogonalRootPairing cutK (c.map i) hrep (c.map m) hmK hroots
  have : Q.rootDatum.IsReduced := Q.isReduced
  have hqs := quasiSplit_of_direction m hR ν hRreg hMK Q.isSplitTorus hmaxK hM
  let P := regularPinning m hR ν hRreg hMK Q.isSplitTorus hmaxK
  let L : LeviCoordinates P.toSplitPinning D S :=
    { weight := A.weight
      index := e
      root := fun a => A.root a.val
      pairing := fun a => A.pairing a.val }
  have hl : RationalKostant.Compatible π ρ P L :=
    ⟨preserves_regularPinning m hR ν hRreg hMK Q.isSplitTorus hmaxK, ha.action⟩
  let C : LocalLevi π ρ S :=
    { G := G
      M := U.M
      redG := hG.isConnectedReductive
      redM := hM
      B := B
      smooth := hB
      special := hs
      i := i
      parabolics := charts
      Q := Q
      P := P
      atM := inferInstanceAs (IsAffineHom Q.torus.toGrp.X.hom)
      A := A
      L := L
      torus := Iso.refl Q.torus
      commutes := hmi.trans (Category.id_comp Q.inclusion).symm
      lattice := by
        intro χ
        change (CommGroupScheme.baseChange b).map (𝟙 Q.torus) ≫ A.weight χ = A.weight χ
        rw [(CommGroupScheme.baseChange b).map_id, Category.id_comp]
      closed := by
        change IsClosedSubgroup (c.map (m ≫ i))
        rw [hmi]
        exact Q.isMaximalTorus.2.1
      ambient := ha
      levi := hl
      weylG := A.weyl_isUnit (p := p) hw
      weylM := L.weyl_isUnit (p := p) hw }
  exact C.exists_integral hG hqs ⟨T, j, hT, hj, hm, t, ht'⟩

end Langlands.Endoscopy.Weighted.LocalModel
